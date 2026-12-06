/*
 *  myfs.c - Implementacao do sistema de arquivos MyFS
 *
 *  Autores: SUPER_PROGRAMADORES_C
 *  Projeto: Trabalho Pratico II - Sistemas Operacionais
 *  Organizacao: Universidade Federal de Juiz de Fora
 *  Departamento: Dep. Ciencia da Computacao
 *
 */

#include <stdio.h>
#include <stdlib.h>
// vfs.h possui um comentario terminado em barra invertida (-Wcomment) e
// nao pode ser alterado; o aviso e' silenciado apenas neste include.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wcomment"
#include "myfs.h"
#include "vfs.h"
#pragma GCC diagnostic pop
#include "inode.h"
#include "util.h"
#include <string.h>
#include <stdbool.h>

// Declaracoes globais
#define SUPERBLOCO_SETOR 1		   // setor onde o superbloco estara no disco
#define RAIZ_INODE 1			   // numero do inode do diretorio raiz
#define MYFS_ASSINATURA 0x4D594653 // "MYFS" em hexadecimal: marca de disco formatado

// Descritor de arquivo: representa um arquivo aberto
typedef struct
{
	int usado;			 // 1 se o descritor esta em uso, 0 caso contrario
	Disk *disco;		 // Disco onde o arquivo esta localizado
	Inode *inode;		 // inode do arquivo (carregado na memoria)
	unsigned int cursor; // Posicao atual do cursor no arquivo
} DescritorArquivo;
// Entrada de diretorio, exatamente como e' gravada no disco.
// inode_number == 0 significa entrada vazia/removida.
typedef struct
{
	unsigned int inode_number;
	char file_name[MAX_FILENAME_LENGTH + 1]; // 255 caracteres + '\0'
} DirEntry;

static DescritorArquivo tabelaFd[MAX_FDS]; // Tabela de descritores de arquivos abertos

// dados do superbloco
static Disk *discoMontado = NULL;	  // Disco atualmente montado
static unsigned int tamBloco;		  // setores por bloco
static unsigned int numInodes;		  // numero de inodes que cabem
static unsigned int bitMapInicio;	  // primeiro setor do bitmap
static unsigned int bitMapNumSetores; // numero de setores que o bitmap ocupa
static unsigned int dadosInicio;	  // primeiro setor da area de dados
static unsigned int numBlocos;		  // quantos blocos de dados existem

// Procura um bloco livre no bitmap, marca como ocupado e retorna
// o endereco (setor inicial) do bloco. Retorna 0 se o disco estiver cheio.
static unsigned int alocarBloco(void)
{
	unsigned char setor[DISK_SECTORDATASIZE];
	for (unsigned int s = 0; s < bitMapNumSetores; s++)
	{
		if (diskReadSector(discoMontado, bitMapInicio + s, setor) < 0)
			return 0;

		for (unsigned int byte = 0; byte < DISK_SECTORDATASIZE; byte++)
		{
			if (setor[byte] == 0xFF)
				continue;
			for (unsigned int bit = 0; bit < 8; bit++)
			{
				unsigned bloco = (s * DISK_SECTORDATASIZE + byte) * 8 + bit;
				if (bloco >= numBlocos)
					return 0; // passou do ultimo bloco o disco esta cheio
				if ((setor[byte] & (1 << bit)) == 0)
				{											// se o bit esta livre
					setor[byte] = setor[byte] | (1 << bit); // marca ocupado

					if (diskWriteSector(discoMontado, bitMapInicio + s, setor) < 0)
						return 0;
					return dadosInicio + bloco * tamBloco;
				}
			}
		}
	}
	return 0;
}

// Faz o inverso do alocarBloco: marca como livre no bitmap o bloco que
// comeca no setor "endereco".
static void liberarBloco(unsigned int endereco)
{
	unsigned int bloco = (endereco - dadosInicio) / tamBloco;
	unsigned int s = bloco / (DISK_SECTORDATASIZE * 8);
	unsigned int byte = (bloco / 8) % DISK_SECTORDATASIZE;
	unsigned int bit = bloco % 8;
	unsigned char setor[DISK_SECTORDATASIZE];

	if (diskReadSector(discoMontado, bitMapInicio + s, setor) < 0)
		return;
	setor[byte] = setor[byte] & ~(1 << bit);
	diskWriteSector(discoMontado, bitMapInicio + s, setor);
}

// le ate n bytes do arquivo do inode, a partir da posicao pos
// retorna quantos bytes ele leu
static int lerDoInode(Inode *in, unsigned int pos, char *buf, unsigned int n)
{
	unsigned int tamArquivo = inodeGetFileSize(in);
	if (pos >= tamArquivo)
	{
		return 0; // cursor da fila no fim do arquivo
	}
	if (pos + n > tamArquivo)
	{
		n = tamArquivo - pos; // nao le depois do final do arquivo
	}

	unsigned int bytesPorBloco = tamBloco * DISK_SECTORDATASIZE;
	unsigned char setor[DISK_SECTORDATASIZE];
	unsigned int lidos = 0;

	while (lidos < n)
	{
		unsigned int p = pos + lidos;				  // posicao no arquivo
		unsigned int numBloco = p / bytesPorBloco;	  // bloco do arquivo;
		unsigned int dentroBloco = p % bytesPorBloco; // bytes dentro do bloco
		unsigned int setorNoBloco = dentroBloco / DISK_SECTORDATASIZE;
		unsigned int dentroSetor = dentroBloco % DISK_SECTORDATASIZE;

		unsigned int endereco = inodeGetBlockAddr(in, numBloco);
		if (endereco == 0)
			return -1;
		if (diskReadSector(discoMontado, endereco + setorNoBloco, setor) < 0)
			return -1;

		// copia do setor o que falta, sem passar do final dele
		unsigned int qtd = DISK_SECTORDATASIZE - dentroSetor;
		if (qtd > n - lidos)
			qtd = n - lidos;
		for (unsigned int k = 0; k < qtd; k++)
		{
			buf[lidos + k] = setor[dentroSetor + k];
		}

		lidos = lidos + qtd;
	}

	return lidos;
}

// escreve n bytes de buf no arquivo do inode, a partir da posicao
// aloca blocos novos quando precisa e atualiza o tamanho do arquivo
// retorna quantos bytes escreveu ou -1 se houve algum erro
static int escreverNoInode(Inode *in, unsigned int pos, const char *buf, unsigned int n)
{
	unsigned int bytesPorBloco = tamBloco * DISK_SECTORDATASIZE;
	unsigned char setor[DISK_SECTORDATASIZE];
	unsigned int escritos = 0;

	// Quantos blocos o arquivo ja tem. Contamos nos mesmos porque o
	// inodeGetBlockAddr do professor trava (segfault) se pedirmos um bloco
	// alem do 8o e o i-node ainda nao tiver extensao.
	unsigned int blocosAtuais = inodeGetFileSize(in) / bytesPorBloco;
	if (inodeGetFileSize(in) % bytesPorBloco != 0)
		blocosAtuais++;
	if (blocosAtuais == 0 && inodeGetBlockAddr(in, 0) != 0)
		blocosAtuais = 1; // arquivo vazio que ja tem o 1o bloco reservado

	while (escritos < n)
	{
		unsigned int p = pos + escritos;
		unsigned int numBloco = p / bytesPorBloco;
		unsigned int dentroBloco = p % bytesPorBloco;
		unsigned int setorNoBloco = dentroBloco / DISK_SECTORDATASIZE;
		unsigned int dentroSetor = dentroBloco % DISK_SECTORDATASIZE;

		unsigned int endereco;
		if (numBloco < blocosAtuais)
		{ // bloco ja existe no arquivo
			endereco = inodeGetBlockAddr(in, numBloco);
		}
		else
		{ // arquivo ainda nao tem esse bloco, aloca um
			endereco = alocarBloco();
			if (endereco == 0)
				break;
			if (inodeAddBlock(in, endereco) < 0)
				break;
			blocosAtuais++;
		}

		// le o setor, troca o pedaco que ira escrever, grava de volta

		if (diskReadSector(discoMontado, endereco + setorNoBloco, setor) < 0)
			return -1;

		unsigned int qtd = DISK_SECTORDATASIZE - dentroSetor;
		if (qtd > n - escritos)
			qtd = n - escritos;
		for (unsigned int k = 0; k < qtd; k++)
		{
			setor[dentroSetor + k] = buf[escritos + k];
		}
		if (diskWriteSector(discoMontado, endereco + setorNoBloco, setor) < 0)
		{
			return -1;
		}
		escritos = escritos + qtd;
	}

	// se escreveu alem do fim antigo, o arquivo cresceu
	if (pos + escritos > inodeGetFileSize(in))
	{
		inodeSetFileSize(in, pos + escritos);
		if (inodeSave(in) < 0)
		{
			return -1;
		}
	}
	return escritos;
}

// Funcao para verificacao se o sistema de arquivos está ocioso, ou seja,
// se nao ha quisquer descritores de arquivos em uso atualmente. Retorna
// um positivo se ocioso ou, caso contrario, 0.
int myFSIsIdle(Disk *d)
{
	for (int i = 0; i < MAX_FDS; i++)
	{
		if (tabelaFd[i].usado && tabelaFd[i].disco == d)
		{
			return 0;
		}
	}
	return 1;
}

// Funcao para formatacao de um disco com o novo sistema de arquivos
// com tamanho de blocos igual a blockSize. Retorna o numero total de
// blocos disponiveis no disco, se formatado com sucesso. Caso contrario,
// retorna -1.
int myFSFormat(Disk *d, unsigned int blockSize)
{
	if (d == NULL || blockSize == 0)
		return -1;
	unsigned int totalSetores = diskGetNumSectors(d);

	// Area de Inodes: 1 inode para cada 8 setores do disco
	numInodes = totalSetores / 8;
	unsigned int setoresInodes = numInodes / inodeNumInodesPerSector();
	if (numInodes % inodeNumInodesPerSector() != 0)
		setoresInodes++;

	// Bitmap: começa logo apos os inodes
	bitMapInicio = inodeAreaBeginSector() + setoresInodes;

	// cada setor de bitmap tem 512 bytes*8bits=4096 blocos
	// guarda o blocksize na global
	tamBloco = blockSize / DISK_SECTORDATASIZE;
	unsigned int setoresRestantes = totalSetores - bitMapInicio;
	unsigned int blocosEstimados = setoresRestantes / tamBloco;
	bitMapNumSetores = blocosEstimados / (DISK_SECTORDATASIZE * 8);
	if (blocosEstimados % (DISK_SECTORDATASIZE * 8) != 0)
		bitMapNumSetores++;

	// dados: começam depois do bitmap
	dadosInicio = bitMapInicio + bitMapNumSetores;
	numBlocos = (totalSetores - dadosInicio) / tamBloco;

	// limpa todos os inodes da area
	for (unsigned int i = 1; i <= numInodes; i++)
	{
		Inode *in = inodeCreate(i, d);
		if (in == NULL)
		{
			return -1;
		}
		free(in);
	}

	// cria o diretorio raiz no inode 1
	Inode *raiz = inodeLoad(RAIZ_INODE, d);
	if (raiz == NULL)
	{
		return -1;
	}
	inodeSetFileType(raiz, FILETYPE_DIR);
	inodeSetFileSize(raiz, 0);
	inodeSetRefCount(raiz, 1);
	if (inodeSave(raiz) < 0)
	{
		free(raiz);
		return -1;
	}
	free(raiz);

	// zera o bitmap: todos os blocos de dados comecam livres
	unsigned char setor[DISK_SECTORDATASIZE];
	for (unsigned int i = 0; i < DISK_SECTORDATASIZE; i++)
	{
		setor[i] = 0;
	}
	for (unsigned int s = 0; s < bitMapNumSetores; s++)
	{
		if (diskWriteSector(d, bitMapInicio + s, setor) < 0)
		{
			return -1;
		}
	}

	// Grava o superbloco no setor 1
	ul2char(MYFS_ASSINATURA, &setor[0]);
	ul2char(tamBloco, &setor[4]);
	ul2char(numInodes, &setor[8]);
	ul2char(bitMapInicio, &setor[12]);
	ul2char(bitMapNumSetores, &setor[16]);
	ul2char(dadosInicio, &setor[20]);
	ul2char(numBlocos, &setor[24]);
	if (diskWriteSector(d, SUPERBLOCO_SETOR, setor) < 0)
	{
		return -1;
	}
	return numBlocos;
}

// Funcao para montagem/desmontagem do sistema de arquivos, se possível.
// Na montagem (x=1) e' a chance de se fazer inicializacoes, como carregar
// o superbloco na memoria. Na desmontagem (x=0), quaisquer dados pendentes
// de gravacao devem ser persistidos no disco. Retorna um positivo se a
// montagem ou desmontagem foi bem sucedida ou, caso contrario, 0.
int myFSxMount(Disk *d, int x)
{
	if (d == NULL)
	{
		return 0;
	}
	if (x == 1)
	{
		unsigned char setor[DISK_SECTORDATASIZE];
		if (diskReadSector(d, SUPERBLOCO_SETOR, setor) < 0)
			return 0;

		// confere a assinatura
		unsigned int assinatura;
		char2ul(&setor[0], &assinatura);
		if (assinatura != MYFS_ASSINATURA)
			return 0;

		// Le os campos na MESMA ordem que o format gravou
		char2ul(&setor[4], &tamBloco);
		char2ul(&setor[8], &numInodes);
		char2ul(&setor[12], &bitMapInicio);
		char2ul(&setor[16], &bitMapNumSetores);
		char2ul(&setor[20], &dadosInicio);
		char2ul(&setor[24], &numBlocos);

		// comeca com a tabela de arquivos abertos vazia
		for (int i = 0; i < MAX_FDS; i++)
		{
			tabelaFd[i].usado = 0;
		}

		discoMontado = d;
		return 1;
	}
	else if (x == 0)
	{
		if (d != discoMontado)
		{
			return 0;
		}
		if (!myFSIsIdle(d))
			return 0;
		discoMontado = NULL;
		return 1;
	}
	return 0;
}

// Remove a(s) barra(s) inicial(is) do caminho: "/doc1" -> "doc1"
static const char *cleanPath(const char *path)
{
	while (*path == '/')
		path++;
	return path;
}

// Retorna o indice de um slot livre na tabela de descritores ou -1
static int findSlot(void)
{
	for (int i = 0; i < MAX_FDS; i++)
	{
		if (tabelaFd[i].usado == 0)
			return i;
	}
	return -1;
}

// Procura "nome" no diretorio. Retorna 1 se achou (entrada preenchida),
// 0 se nao achou (*pos fica no fim do diretorio) e -1 em caso de erro.
static int buscarEntrada(Inode *dir, const char *nome, DirEntry *entrada, unsigned int *pos)
{
	*pos = 0;
	while (1)
	{
		int lidos = lerDoInode(dir, *pos, (char *)entrada, sizeof(*entrada));
		if (lidos < 0)
			return -1;
		if (lidos < (int)sizeof(*entrada))
			return 0; // fim do diretorio
		if (entrada->inode_number != 0 && strcmp(nome, entrada->file_name) == 0)
			return 1;
		*pos += sizeof(*entrada);
	}
}

// Funcao para abertura de um arquivo, a partir do caminho especificado
// em path, no disco montado especificado em d, no modo Read/Write,
// criando o arquivo se nao existir. Retorna um descritor de arquivo,
// em caso de sucesso. Retorna -1, caso contrario.
int myFSOpen(Disk *d, const char *path)
{
	if (d == NULL || d != discoMontado || path == NULL)
		return -1;

	const char *nome = cleanPath(path);
	if (nome[0] == '\0' || strlen(nome) > MAX_FILENAME_LENGTH)
		return -1;

	int slot = findSlot();
	if (slot == -1)
		return -1;

	Inode *raiz = inodeLoad(RAIZ_INODE, d);
	if (raiz == NULL)
		return -1;

	DirEntry entrada = {
		.inode_number = 0,
		.file_name = {'\0'},
	};
	Inode *inode;
	unsigned int pos = 0;

	int r = buscarEntrada(raiz, nome, &entrada, &pos);
	bool leitura_parcial = r < 0;
	if (leitura_parcial)
	{
		free(raiz);
		return -1;
	}

	bool arquivo_existe = r == 1;
	if (arquivo_existe)
	{

		inode = inodeLoad(entrada.inode_number, d);
		if (inode == NULL || inodeGetFileType(inode) == FILETYPE_DIR)
		{
			free(inode);
			free(raiz);
			return -1;
		}
	}
	else
	{
		unsigned int numero = inodeFindFreeInode(RAIZ_INODE + 1, d);
		bool todos_inodes_ocupados = numero == 0 || numero > numInodes;
		if (todos_inodes_ocupados)
		{
			free(raiz);
			return -1;
		}
		inode = inodeCreate(numero, d);
		if (inode == NULL)
		{
			free(raiz);
			return -1;
		}
		inodeSetFileType(inode, FILETYPE_REGULAR);
		inodeSetRefCount(inode, 1);

		unsigned int bloco = alocarBloco();
		if (bloco == 0)
		{
			free(inode);
			free(raiz);
			return -1;
		}
		if (inodeAddBlock(inode, bloco) < 0)
		{
			liberarBloco(bloco);
			free(inode);
			free(raiz);
			return -1;
		}

		// Acrescenta a entrada no fim do diretorio raiz
		DirEntry nova;
		memset(&nova, 0, sizeof(nova));
		nova.inode_number = numero;
		strcpy(nova.file_name, nome);

		unsigned int tamanhoAntigo = inodeGetFileSize(raiz);
		int escritos = escreverNoInode(raiz, pos, (char *)&nova, sizeof(nova));
		bool sucesso = escritos == (int)sizeof(nova);
		if (!sucesso)
		{
			// escrita falhou ou ficou pela metade (disco cheio): desfaz tudo
			inodeSetFileSize(raiz, tamanhoAntigo);
			inodeSave(raiz);
			inodeClear(inode);
			liberarBloco(bloco);
			free(inode);
			free(raiz);
			return -1;
		}
	}

	tabelaFd[slot].usado = 1;
	tabelaFd[slot].disco = d;
	tabelaFd[slot].inode = inode;
	tabelaFd[slot].cursor = 0;
	free(raiz);
	return slot + 1; // descritores comecam em 1
}

// Funcao para a leitura de um arquivo, a partir de um descritor de arquivo
// existente. Os dados devem ser lidos a partir da posicao atual do cursor
// e copiados para buf. Terao tamanho maximo de nbytes. Ao fim, o cursor
// deve ter posicao atualizada para que a proxima operacao ocorra a partir
// do próximo byte apos o ultimo lido. Retorna o numero de bytes
// efetivamente lidos em caso de sucesso ou -1, caso contrario.
int myFSRead(int fd, char *buf, unsigned int nbytes)
{
	if (fd < 1 || fd > MAX_FDS)
		return -1;
	if (!tabelaFd[fd - 1].usado)
		return -1;
	if (buf == NULL)
		return -1;

	int lidos = lerDoInode(tabelaFd[fd - 1].inode, tabelaFd[fd - 1].cursor, buf, nbytes);
	if (lidos < 0)
		return -1;

	tabelaFd[fd - 1].cursor += lidos;
	return lidos;
}

// Funcao para a escrita de um arquivo, a partir de um descritor de arquivo
// existente. Os dados de buf sao copiados para o disco a partir da posição
// atual do cursor e terao tamanho maximo de nbytes. Ao fim, o cursor deve
// ter posicao atualizada para que a proxima operacao ocorra a partir do
// proximo byte apos o ultimo escrito. Retorna o numero de bytes
// efetivamente escritos em caso de sucesso ou -1, caso contrario
int myFSWrite(int fd, const char *buf, unsigned int nbytes)
{
	if (fd < 1 || fd > MAX_FDS)
		return -1;
	if (!tabelaFd[fd - 1].usado)
		return -1;
	if (buf == NULL)
		return -1;

	int escritos = escreverNoInode(tabelaFd[fd - 1].inode, tabelaFd[fd - 1].cursor, buf, nbytes);
	if (escritos < 0)
		return -1;

	tabelaFd[fd - 1].cursor += escritos;
	return escritos;
}

// Funcao para fechar um arquivo, a partir de um descritor de arquivo
// existente. Retorna 0 caso bem sucedido, ou -1 caso contrario
int myFSClose(int fd)
{
	if (fd < 1 || fd > MAX_FDS)
		return -1;
	if (!tabelaFd[fd - 1].usado)
		return -1;

	int resultado = 0;
	if (inodeSave(tabelaFd[fd - 1].inode) < 0)
		resultado = -1;

	free(tabelaFd[fd - 1].inode);

	tabelaFd[fd - 1].inode = NULL;
	tabelaFd[fd - 1].disco = NULL;
	tabelaFd[fd - 1].cursor = 0;
	tabelaFd[fd - 1].usado = 0;

	return resultado;
}

// Funcao para abertura de um diretorio, a partir do caminho
// especificado em path, no disco indicado por d, no modo Read/Write,
// criando o diretorio se nao existir. Retorna um descritor de arquivo,
// em caso de sucesso. Retorna -1, caso contrario.
int myFSOpenDir(Disk *d, const char *path)
{
	if (d == NULL || d != discoMontado || path == NULL)
		return -1;

	if (strcmp(path, "/") != 0 && strcmp(path, "") != 0)
		return -1;

	int slot = findSlot();
	if (slot == -1)
		return -1;

	Inode *raiz = inodeLoad(RAIZ_INODE, d);
	if (raiz == NULL)
		return -1;

	tabelaFd[slot].cursor = 0;
	tabelaFd[slot].disco = d;
	tabelaFd[slot].inode = raiz;
	tabelaFd[slot].usado = 1;

	return slot + 1;
}

// Funcao para a leitura de um diretorio, identificado por um descritor
// de arquivo existente. Os dados lidos correspondem a uma entrada de
// diretorio na posicao atual do cursor no diretorio. O nome da entrada
// e' copiado para filename, como uma string terminada em \0 (max 255+1).
// O numero do inode correspondente 'a entrada e' copiado para inumber.
// Retorna 1 se uma entrada foi lida, 0 se fim de diretorio ou -1 caso
// mal sucedido
int myFSReadDir(int fd, char *filename, unsigned int *inumber)
{
	if (filename == NULL || inumber == NULL)
		return -1;
	int idx_fd = fd - 1;
	if (idx_fd < 0 || idx_fd >= MAX_FDS)
		return -1;
	if (!tabelaFd[idx_fd].usado)
		return -1;
	if (inodeGetFileType(tabelaFd[idx_fd].inode) != FILETYPE_DIR)
		return -1;
	DirEntry diretorio;
	int lidos = lerDoInode(tabelaFd[idx_fd].inode, tabelaFd[idx_fd].cursor, (char *)&diretorio, sizeof(diretorio));
	if (lidos < 0)
		return -1;
	if (lidos < (int)sizeof(diretorio))
		return 0; // fim do diretorio
	tabelaFd[idx_fd].cursor += sizeof(diretorio);
	*inumber = diretorio.inode_number;
	strcpy(filename, diretorio.file_name);
	return 1;
}

// Funcao para adicionar uma entrada a um diretorio, identificado por um
// descritor de arquivo existente. A nova entrada tera' o nome indicado
// por filename e apontara' para o numero de i-node indicado por inumber.
// Retorna 0 caso bem sucedido, ou -1 caso contrario.
int myFSLink(int fd, const char *filename, unsigned int inumber)
{
	(void)fd;
	(void)filename;
	(void)inumber;
	return -1;
}

// Funcao para remover uma entrada existente em um diretorio,
// identificado por um descritor de arquivo existente. A entrada e'
// identificada pelo nome indicado em filename. Retorna 0 caso bem
// sucedido, ou -1 caso contrario.
int myFSUnlink(int fd, const char *filename)
{
	if (fd < 1 || fd > MAX_FDS)
		return -1;
	if (!tabelaFd[fd - 1].usado)
		return -1;
	if (filename == NULL)
		return -1;

	Inode *dir = tabelaFd[fd - 1].inode;

	DirEntry entrada;
	unsigned int pos;
	int achou = buscarEntrada(dir, filename, &entrada, &pos);
	if (achou != 1)
		return -1;

	memset(&entrada, 0, sizeof(entrada));

	int escritos = escreverNoInode(dir, pos, (const char *)&entrada, sizeof(entrada));
	if (escritos != (int)sizeof(entrada))
		return -1;

	return 0;
}

// Funcao para fechar um diretorio, identificado por um descritor de
// arquivo existente. Retorna 0 caso bem sucedido, ou -1 caso contrario.
int myFSCloseDir(int fd)
{
	if (fd < 1 || fd > MAX_FDS)
		return -1;
	if (!tabelaFd[fd - 1].usado)
		return -1;

	int resultado = 0;
	if (inodeSave(tabelaFd[fd - 1].inode) < 0)
		resultado = -1;

	free(tabelaFd[fd - 1].inode);

	tabelaFd[fd - 1].inode = NULL;
	tabelaFd[fd - 1].disco = NULL;
	tabelaFd[fd - 1].cursor = 0;
	tabelaFd[fd - 1].usado = 0;

	return resultado;
}

// Funcao para instalar seu sistema de arquivos no S.O., registrando-o junto
// ao virtual FS (vfs). Retorna um identificador unico (slot), caso
// o sistema de arquivos tenha sido registrado com sucesso.
// Caso contrario, retorna -1
int installMyFS(void)
{
	FSInfo *info = malloc(sizeof(FSInfo)); // Aloca memoria para a estrutura FSInfo
	if (info == NULL)
	{
		return -1; // sistema de arquivos nao registrado
	}
	info->fsid = 1;		   // Identificador do tipo de sistema de arquivos
	info->fsname = "MyFS"; // Nome do tipo de sistema de arquivos

	// Funcoes para arquivos
	info->isidleFn = myFSIsIdle; // Funcao para verificacao se o sistema de arquivos está ocioso
	info->formatFn = myFSFormat; // Funcao para formatacao de um disco com o novo sistema de arquivos
	info->xMountFn = myFSxMount; // Funcao para montagem/desmontagem
	info->openFn = myFSOpen;	 // Funcao para abertura
	info->readFn = myFSRead;	 // Funcao para a leitura
	info->writeFn = myFSWrite;	 // Funcao para a escrita
	info->closeFn = myFSClose;	 // Funcao para fechar

	// Funcoes para diretorios
	info->opendirFn = myFSOpenDir;	 // Funcao para abertura
	info->readdirFn = myFSReadDir;	 // Funcao para a leitura
	info->linkFn = myFSLink;		 // Funcao para adicionar uma entrada
	info->unlinkFn = myFSUnlink;	 // Funcao para remover uma entrada
	info->closedirFn = myFSCloseDir; // Funcao para fechar

	return vfsRegisterFS(info); // Registra o sistema de arquivos junto ao vfs
}