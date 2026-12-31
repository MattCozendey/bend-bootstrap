// The numbers of Runtime/impl.bend (reserve, gather, major, room, ensure, alloc), over ALL runs of an adversary:
// which cells live, how much is asked for, how many roots. Live words are at most L, a room at most A words, roots at most R.
// FAIL: a point where one lane says "no more memory". MODE says which states a run may start from:
//   0  only the start of the program (the law of today)
//   1  also: each state right after a collection, again, with a memory of any size up to the most (the way back to a checkpoint),
//      and each state that a stop leaves (all collected from Layout.old on, with any live words and any room asked for)
//   2  as 1, but wrong: the way back keeps the top that the lanes had
//   3  as 1, but wrong: the way back also gives the pages of the lanes' pieces to nobody (the most pages are less by PIECES)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <unordered_set>
#include <vector>
#include <string>
#include <algorithm>
using namespace std;
int s0=1,Y=4,S=1,K=1,G=2,X=1,R=1,L=3,A=5,B=1,M=0,MODE=0,PIECES=0;
int O,LIM0,AGAIN;
struct St{int hp,lim,from,to,top,full,end,la,ly,ln,fresh;};
static uint64_t key(const St&a){uint64_t h=0;for(int v:{a.hp,a.lim,a.from,min(a.to,2*M),a.top,a.full,a.end,a.la,a.ly,a.ln,a.fresh})h=h*131+v+1;return h;}
unordered_set<uint64_t> seen;vector<pair<St,int>> q;vector<string> how;size_t fails=0;string firstFail;
void add(const St&a,int from,const char*w){St b=a;b.to=min(b.to,2*M);if(seen.insert(key(b)).second){q.push_back({b,from});how.push_back(w);}}
void fail(int at,const char*w){if(!fails++){string t=w;for(int i=at;i>=0;i=q[i].second){auto&a=q[i].first;char b[200];snprintf(b,200,"\n   <- %s: hp %d lim %d from %d to %d top %d full %d end %d live %d/%d/%d",how[i].c_str(),a.hp,a.lim,a.from,a.to,a.top,a.full,a.end,a.la,a.ly,a.ln);t+=b;}firstFail=t;}}
bool ensure(St&a,int e,int most){while(a.end<e){if(a.end+(1+X)*G<=most)a.end+=(1+X)*G;else if(a.end+G<=most)a.end+=G;else return false;}return true;}
int most(){return MODE==3?M-PIECES:M;}
bool room(St&a,int m){if(Y-S<m){if(!ensure(a,a.top+m+S,most()))return false;a.hp=a.top;a.lim=a.top+m;}return true;}
bool major_(St&a,int n,int m){int t3=a.top,t4=a.from;if(!ensure(a,t3+n+(t3-t4),most()))return false;
  int v=a.ly;if(t4==O){v=a.la+a.ly;a.la=0;a.ly=v;}int u=n+v;a.top=t4+u;a.to=a.top+2*u+max(K,(a.top-O)/2);if(t4==O)a.full=a.top+u/2+K;return room(a,m);}
bool gather(St&a,int n,int m,int u){int to1=a.to;a.top+=a.ln;a.ly+=a.ln;a.ln=0;a.hp=s0;if(a.top<u)return room(a,m);
  if(!ensure(a,a.top+(a.top-O)+2*m+AGAIN,most())){a.from=O;return major_(a,n,m);}if(a.top<to1)return room(a,m);return major_(a,n,m);}
bool reserve(St&a,int n){if(a.lim!=LIM0){a.top=a.hp;a.hp=s0;a.lim=LIM0;a.ly+=a.ln;a.ln=0;}if(!ensure(a,a.top+n+(a.hp-s0),most()))return false;a.top+=n;return true;}
int main(int c,char**v){for(int i=1;i<c;i++){string x=v[i];auto p=x.find('=');string k=x.substr(0,p);int n=atoi(x.c_str()+p+1);
  if(k=="Y")Y=n;if(k=="S")S=n;if(k=="K")K=n;if(k=="G")G=n;if(k=="X")X=n;if(k=="R")R=n;if(k=="L")L=n;if(k=="A")A=n;if(k=="B")B=n;if(k=="M")M=n;if(k=="MODE")MODE=n;if(k=="PIECES")PIECES=n;}
  O=s0+Y;LIM0=O-S;AGAIN=2*(Y+S)+3*R+3;int need=3*L+2*A+O+2*(K+Y+S)+6*R+G;if(M<=0)M=need+M;
  St a{s0,LIM0,O,O+K,O,O+K,min(M,O+G),0,0,0,1};add(a,-1,"start");
  // what a stop leaves: n roots and v live words from Layout.old on, all young, and then the room for m words
  if(MODE)for(int n=0;n<=R;n++)for(int v=0;v<=L;v++)for(int m=0;m<=A;m++)for(int e=max(O+G,O+n+v);e<=M;e++){int u=n+v,t=O+u;St b{s0,LIM0,O,t+2*u+max(K,u/2),t,t+u/2+K,e,0,v,0,1};
    if(!room(b,m)){fail(-1,"the room of a stop");continue;}add(b,-1,"stop");}
  for(size_t i=0;i<q.size();i++){if(fails>0&&!getenv("ALL"))break;St a=q[i].first;int live=a.la+a.ly+a.ln;
    // a new cell, live or not; a cell dies
    if(a.hp<a.lim){St b=a;b.hp++;b.fresh=0;add(b,i,"dead cell");if(live<L){b.ln++;add(b,i,"live cell");}}
    if(a.la){St b=a;b.la--;add(b,i,"old one dies");}if(a.ly){St b=a;b.ly--;add(b,i,"young one dies");}if(a.ln){St b=a;b.ln--;add(b,i,"new one dies");}
    // a collection for m words that do not fit. A live root is a word that the cells need: it is no cell
    for(int n=0;n<=R;n++)for(int m=1;m<=A;m++)if(a.hp+m>a.lim){St b=a;if(!reserve(b,n)||!gather(b,n,m,b.full)){fail(i,"a collection");continue;}b.fresh=1;add(b,i,"collected");}
    // a turn ends and the next one starts with an input: Rt.alloc, for a room of m words
    for(int m=1;m<=A;m++)for(int far=0;far<2;far++){St b=a;if(!reserve(b,1)){fail(i,"alloc");continue;}int f=b.from;int half=(f+O)/2;b.from=((far?half:f)<b.full)?f:O;b.to=0;
      if(!gather(b,1,m,0)){fail(i,"alloc");continue;}int u=(b.top-b.from)+m;b.to=b.top+2*u+max(K,(b.top-O)/2);if(b.top<K+O)b.from=O;else{b.from=b.top;b.la+=b.ly;b.ly=0;}b.fresh=1;add(b,i,"new turn");}
    if(MODE&&a.fresh){for(int e=a.end+1;e<=M;e++){St b=a;b.end=e;if(MODE==2)b.top=min(e,b.top+(e-a.end));add(b,i,"way back");}}
  }
  printf("MODE %d L %d A %d need %d M %d: %zu states, %zu fails %s\n",MODE,L,A,need,M,q.size(),fails,fails?firstFail.substr(0,900).c_str():"");}

