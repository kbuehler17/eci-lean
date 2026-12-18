// g(n): max family A in S_n, every quotient a^-1 b (a!=b) has an even cycle avoiding point s=n-1.
// Cayley graph clique. WLOG id in A; second element c ranges over orbit reps of the connection set
// under conjugation by Stab(s) (key: cycle type of c and length of the cycle through s).
// Then exact max clique (greedy colouring bound, bitsets) in common neighbourhood of id and c.
// usage: gclq n [lb]   prints best size and a witness.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define MAXN 10
int n,N,s; unsigned char (*P)[MAXN];
int fact(int k){return k<=1?1:k*fact(k-1);}
int rankp(const unsigned char*p){int r=0;for(int i=0;i<n;i++){int c=0;for(int j=i+1;j<n;j++)if(p[j]<p[i])c++;r=r*(n-i)+c;}return r;}
int good(const unsigned char*g){ // even cycle avoiding s
  int seen[MAXN]={0};
  for(int i=0;i<n;i++)if(!seen[i]){int L=0,hs=0,j=i;while(!seen[j]){seen[j]=1;if(j==s)hs=1;L++;j=g[j];}if(L%2==0&&!hs)return 1;}
  return 0;}
int *Cs; int nC; char *inC;
int W; // words
typedef uint64_t u64;
int *V; int nV; u64 **adj; int best; int *cur,*bestset; int curn;
static int popc(u64 x){return __builtin_popcountll(x);}
void expand(u64*cand,int depth){
  // greedy colouring order
  int cnt=0; for(int w=0;w<W;w++)cnt+=popc(cand[w]);
  if(cnt==0){ if(depth>best){best=depth;memcpy(bestset,cur,sizeof(int)*depth);fprintf(stderr,"  new best %d\n",best+2);} return; }
  int *order=malloc(sizeof(int)*cnt),*col=malloc(sizeof(int)*cnt); int k=0;
  u64 *Q=malloc(8*W),*Rm=malloc(8*W); memcpy(Rm,cand,8*W); int color=0;
  while(1){int any=0;for(int w=0;w<W;w++)if(Rm[w]){any=1;break;} if(!any)break; color++;
    memcpy(Q,Rm,8*W);
    for(int w=0;w<W;w++)while(Q[w]){int b=__builtin_ctzll(Q[w]);int v=w*64+b;Q[w]&=Q[w]-1;
      Rm[w]&=~(1ULL<<b); for(int x=0;x<W;x++)Q[x]&=~adj[v][x]; order[k]=v;col[k]=color;k++;}
  }
  u64*nc=malloc(8*W);
  for(int i=k-1;i>=0;i--){ if(depth+col[i]<=best)break; int v=order[i];
    cur[depth]=v; for(int w=0;w<W;w++)nc[w]=cand[w]&adj[v][w];
    expand(nc,depth+1); cand[v/64]&=~(1ULL<<(v%64)); }
  free(nc);free(order);free(col);free(Q);free(Rm);
}
int main(int argc,char**argv){
  n=atoi(argv[1]); s=n-1; N=fact(n); int lb=argc>2?atoi(argv[2]):0;
  P=malloc(N*MAXN); unsigned char p[MAXN]; for(int i=0;i<n;i++)p[i]=i;
  // enumerate perms lexicographically
  for(int r=0;r<N;r++){memcpy(P[r],p,n);
    int i=n-2;while(i>=0&&p[i]>p[i+1])i--; if(i<0)break; int j=n-1;while(p[j]<p[i])j--; unsigned char t=p[i];p[i]=p[j];p[j]=t;
    for(int a=i+1,b=n-1;a<b;a++,b--){t=p[a];p[a]=p[b];p[b]=t;}}
  inC=calloc(N,1); for(int r=1;r<N;r++) if(good(P[r])) inC[r]=1;
  int tot=0; for(int r=0;r<N;r++)tot+=inC[r]; fprintf(stderr,"n=%d |C|=%d\n",n,tot);
  // inverse and multiply via ranks
  int overall=0; int seenkey[1<<12]; memset(seenkey,0,sizeof seenkey);
  cur=malloc(sizeof(int)*N); bestset=malloc(sizeof(int)*N); V=malloc(sizeof(int)*N);
  int bestc=-1; int *bestA=malloc(sizeof(int)*N); int bestAn=0;
  for(int c=1;c<N;c++) if(inC[c]){
    // key
    int seen[MAXN]={0},key=0,ls=0; int lens[MAXN]={0};
    for(int i=0;i<n;i++)if(!seen[i]){int L=0,hs=0,j=i;while(!seen[j]){seen[j]=1;if(j==s)hs=1;L++;j=P[c][j];}lens[L]++;if(hs)ls=L;}
    for(int L=1;L<=n;L++)key=key*3+ (lens[L]>2?2:lens[L]); // crude but injective for n<=10? use full below
    key=0; for(int L=1;L<=n;L++) key=key*(n+1)+lens[L]; key=key*(n+1)+ls; key%= (1<<12);
    // full-key dedupe with a small list
    static long keys[4096]; static int nk=0; long fk=0; for(int L=1;L<=n;L++) fk=fk*(n+1)+lens[L]; fk=fk*(n+1)+ls;
    int dup=0; for(int q=0;q<nk;q++) if(keys[q]==fk){dup=1;break;} if(dup)continue; keys[nk++]=fk;
    // V = { x : x in C, c^-1 x in C }, x != c
    unsigned char ci[MAXN]; for(int i=0;i<n;i++)ci[P[c][i]]=i;
    nV=0; for(int x=1;x<N;x++) if(x!=c&&inC[x]){unsigned char q[MAXN];for(int i=0;i<n;i++)q[i]=ci[P[x][i]]; if(inC[rankp(q)])V[nV++]=x;}
    W=(nV+63)/64; adj=malloc(sizeof(u64*)*nV);
    for(int a=0;a<nV;a++){adj[a]=calloc(W,8); unsigned char ai[MAXN];for(int i=0;i<n;i++)ai[P[V[a]][i]]=i;
      for(int b=0;b<nV;b++)if(b!=a){unsigned char q[MAXN];for(int i=0;i<n;i++)q[i]=ai[P[V[b]][i]]; if(inC[rankp(q)])adj[a][b/64]|=1ULL<<(b%64);}}
    u64*cand=malloc(8*W); memset(cand,0,8*W); for(int a=0;a<nV;a++)cand[a/64]|=1ULL<<(a%64);
    best = (overall>lb?overall:lb)-2; if(best<0)best=0; int before=best;
    fprintf(stderr,"c=%d key=%ld nV=%d start best %d\n",c,fk,nV,best+2);
    expand(cand,0);
    if(best>before || (best+2>overall && best>before)){ overall=best+2; bestc=c; bestAn=best; for(int i=0;i<best;i++)bestA[i]=V[bestset[i]]; }
    printf("class key %ld: max >= %d (improved=%d)\n",fk,best+2,best>before); fflush(stdout);
    for(int a=0;a<nV;a++)free(adj[a]); free(adj); free(cand);
  }
  printf("g(%d) = %d (lb given %d)\n",n,overall>lb?overall:lb,lb);
  if(bestc>=0){printf("witness: id, c=");for(int i=0;i<n;i++)printf("%d",P[bestc][i]);for(int k=0;k<bestAn;k++){printf(" ");for(int i=0;i<n;i++)printf("%d",P[bestA[k]][i]);}printf("\n");}
}
