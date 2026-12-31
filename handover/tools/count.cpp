// meter BOOK.bendtt FUEL REGEX.. : counts the steps that the comparisons of a def take, as the terms and rules in the book format say.
// A measuring tool only, no judge: it leaves out termination and use counts.
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <unordered_map>
#include <algorithm>
#include <regex>
#include <chrono>
#include <sys/mman.h>
#include <sys/stat.h>
#include <fcntl.h>
#include <unistd.h>
#include <pthread.h>
#include <sys/wait.h>
using namespace std;
typedef uint64_t u64;
enum Tag:uint8_t{Var,Ref,Ann,Let,Typ,Min,All,Lam,App,Sig,Tup,Prj,Enu,Lab,Mat,Efq,Eql,Rfl,Rwt};
struct T{double sz;Tag t;uint8_t q;int v;int mf;u64 h;const T*a,*b,*c;const vector<int>*ks;};
typedef const T*P;
static char*ar=0;static size_t left_=0,total=0;static size_t MAXB=9ull<<30;
struct Stop{string s;};
static T*fresh(){if(left_<sizeof(T)){size_t n=64<<20;ar=(char*)malloc(n);left_=n;total+=n;if(total>MAXB)throw Stop{"meter: memory"};}T*r=(T*)ar;ar+=sizeof(T);left_-=sizeof(T);return r;}
static inline u64 mix(u64 x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;x^=x>>33;return x;}
static double WK=0,WZ=0,WE=0,BIG=0;static inline void chg(double&w,double x){w+=x;if(x>BIG)BIG=x;}
static P mk(Tag t,int q=0,int v=0,P a=0,P b=0,P c=0,const vector<int>*ks=0){
  T*r=fresh();r->t=t;r->q=q;r->v=v;r->a=a;r->b=b;r->c=c;r->ks=ks;r->sz=1+(a?a->sz:0)+(b?b->sz:0)+(c?c->sz:0);
  u64 h=mix(t*31+q*7+(u64)v*1000003+17);if(a)h=mix(h*3+a->h);if(b)h=mix(h*5+b->h+1);if(c)h=mix(h*7+c->h+2);if(ks)for(int k:*ks)h=mix(h*11+k);
  r->h=h;int m=0;
  if(t==Var)m=v+1;
  else{auto lo=[](P x,int d){return x?max(0,x->mf-d):0;};
    switch(t){case Let:m=max(lo(a,0),lo(b,1));break;case All:case Sig:m=max(lo(a,0),lo(b,1));break;case Lam:m=lo(a,1);break;
      case Rwt:m=max(lo(a,0),max(lo(b,2),lo(c,0)));break;default:m=max(lo(a,0),max(lo(b,0),lo(c,0)));}}
  r->mf=m;return r;}
static double eqw(P a,P b,bool&e){if(a==b||(a&&b&&a->h==b->h&&a->t==b->t&&a->q==b->q&&a->v==b->v)){e=true;return a?a->sz:0;}e=false;if(!a||!b||a->t!=b->t||a->q!=b->q||a->v!=b->v)return 1;
  double w=1;bool f;if(a->a||b->a){w+=eqw(a->a,b->a,f);if(!f)return w;}if(a->b||b->b){w+=eqw(a->b,b->b,f);if(!f)return w;}if(a->c||b->c){w+=eqw(a->c,b->c,f);}return w;}
static bool eq(P a,P b){bool e;chg(WE,eqw(a,b,e));return e;}
// names
static unordered_map<string,int> nid;static vector<string> nm;
static int id(const string&s){auto i=nid.find(s);if(i!=nid.end())return i->second;int n=nm.size();nid[s]=n;nm.push_back(s);return n;}
static int lQ0,lQ1,lQ2;
struct Def{P T_,v;bool o;};
// binder depth of child
static P map3(P t,P a,P b,P c){if(a==t->a&&b==t->b&&c==t->c)return t;return mk(t->t,t->q,t->v,a,b,c,t->ks);}
static P shift(P t,int by,int d){if(!t||by==0||t->mf<=d)return t;
  switch(t->t){case Var:return mk(Var,0,t->v+by);
  case Let:case All:case Sig:{P a=shift(t->a,by,d),b=shift(t->b,by,d+1);return map3(t,a,b,0);}
  case Lam:return map3(t,shift(t->a,by,d+1),0,0);
  case Rwt:{P a=shift(t->a,by,d),b=shift(t->b,by,d+2),c=shift(t->c,by,d);return map3(t,a,b,c);}
  default:{P a=shift(t->a,by,d),b=shift(t->b,by,d),c=shift(t->c,by,d);return map3(t,a,b,c);}}}
// generic substitution
template<class F>static P sub(P t,int d,F&f){if(!t||t->mf<=d)return t;
  switch(t->t){case Var:return f(t->v-d,d,t);
  case Let:case All:case Sig:{P a=sub(t->a,d,f),b=sub(t->b,d+1,f);return map3(t,a,b,0);}
  case Lam:return map3(t,sub(t->a,d+1,f),0,0);
  case Rwt:{P a=sub(t->a,d,f),b=sub(t->b,d+2,f),c=sub(t->c,d,f);return map3(t,a,b,c);}
  default:{P a=sub(t->a,d,f),b=sub(t->b,d,f),c=sub(t->c,d,f);return map3(t,a,b,c);}}}
typedef vector<P> Env; // outermost first: index i is e[size-1-i]
static P subEnv(const Env&e,P t){WK+=t->sz;if(e.empty())return t;int n=e.size();auto f=[&](int i,int d,P){return i<n?shift(e[n-1-i],d,0):mk(Var,0,i-n+d);};return sub(t,0,f);}
static P inst(P f,P v){chg(WK,f->sz);auto g=[&](int i,int d,P){return i==0?shift(v,d,0):mk(Var,0,i-1+d);};return sub(f,0,g);}
struct Sp{int q;P x;const Sp*n;};
static const Sp*cons(int q,P x,const Sp*n){static char*p=0;static size_t l=0;if(l<sizeof(Sp)){p=(char*)malloc(16<<20);l=16<<20;total+=l;}Sp*r=(Sp*)p;p+=sizeof(Sp);l-=sizeof(Sp);r->q=q;r->x=x;r->n=n;return r;}
static P spine(P t,const Sp*xs){for(;xs;xs=xs->n)t=mk(App,xs->q,0,t,xs->x);return t;}
static bool takes(P t){return t->t==Lam||t->t==Prj||t->t==Mat||t->t==Efq;}
static P head(P t){while(t->t==App)t=t->a;return t;}
static bool node(P t){if(t->t==App&&t->b->t==Var)return takes(head(t->a));return takes(t);}
static bool binds(P t){return t->t==All||t->t==Lam||t->t==Sig||t->t==Rwt;}
static P LAB(int k){return mk(Lab,0,k);}
static P qmin(P a,P b){auto is=[](P x,int l){return x->t==Lab&&x->v==l;};if(is(a,lQ2))return b;if(is(b,lQ2))return a;if(is(a,lQ0)||is(b,lQ0))return LAB(lQ0);if(is(a,lQ1)&&is(b,lQ1))return a;return mk(Min,0,0,a,b);}
// book
static char*buf;static size_t blen;static unordered_map<int,size_t> at;static unordered_map<int,Def> defs;
static Def*get(int k);
static u64 fuel;static bool nil;static bool clear_=false;static unordered_map<int,u64> unf;
static inline void burn(){if(fuel==0)throw Stop{"out of fuel"};fuel--;}
static P wnf(P t,const Sp*xs,bool cl);
static P val(bool cl,int q,P t){if(!cl||q!=2)return t;burn();P r=wnf(t,0,true);if(r->t==Tup){P a=val(true,r->q==0?0:2,r->a);P b=val(true,2,r->b);return mk(Tup,r->q,0,a,b);}return r;}
struct St{P t;Env*e;const Sp*xs;};
static bool fire(P&t,Env&e,const Sp*&xs,bool cl){
  if(t->t==App&&t->b->t==Var&&node(t)){P x=subEnv(e,t->b);xs=cons(t->q,x,xs);t=t->a;return true;}
  if(!xs)return false;
  if(t->t==Lam){burn();P x=val(cl,t->q,xs->x);e.push_back(x);t=t->a;xs=xs->n;return true;}
  if(t->t==Prj){burn();P x=wnf(xs->x,0,cl);if(x->t!=Tup)return false;int fq=x->q==0?0:x->q==1?xs->q:2;xs=cons(fq,x->a,cons(xs->q,x->b,xs->n));t=t->a;return true;}
  if(t->t==Mat){burn();P x=wnf(xs->x,0,cl);if(x->t!=Lab)return false;if(x->v==t->v){t=t->a;xs=xs->n;}else{xs=cons(xs->q,x,xs->n);t=t->b;}return true;}
  return false;}
static P run(P t,const Sp*xs,bool cl){Env e;for(;;){burn();if(fire(t,e,xs,cl))continue;if(takes(t))return 0;return spine(subEnv(e,t),xs);}}
static P wnf(P t,const Sp*xs,bool cl){for(;;){burn();
  switch(t->t){
  case Ann:t=t->a;break;
  case Let:{P v=val(cl,t->q,t->a);t=inst(t->b,v);break;}
  case App:xs=cons(t->q,t->b,xs);t=t->a;break;
  case Rwt:{P e=wnf(t->a,0,cl);if(e->t==Rfl){t=t->c;break;}return spine(mk(Rwt,0,0,e,t->b,t->c),xs);}
  case Min:{P a=wnf(t->a,0,cl),b=wnf(t->b,0,cl);return spine(qmin(a,b),xs);}
  case Ref:{if(!nil){Def*d=get(t->v);if(d&&(clear_||!d->o)){P r=run(d->v,xs,cl);if(r){unf[t->v]++;t=r;xs=0;break;}}}return spine(t,xs);}
  default:{Env e;P u=t;const Sp*ys=xs;if(fire(u,e,ys,cl)){t=subEnv(e,u);xs=ys;break;}return spine(t,xs);}}}}
static string show(P t,int lim=400);
static u64 convs=0;
static bool conv(P a,P b,bool cl){burn();convs++;if(eq(a,b))return true;a=wnf(a,0,cl);b=wnf(b,0,cl);
  if(a->t!=b->t){return false;}
  bool c2=cl&&!binds(a);
  switch(a->t){
  case Lam:if((a->q==2?1:a->q)!=(b->q==2?1:b->q))return false;return conv(a->a,b->a,c2);
  case All:case App:case Sig:case Tup:if(a->q!=b->q)return false;return conv(a->a,b->a,c2)&&conv(a->b,b->b,c2);
  case Prj:case Typ:return conv(a->a,b->a,c2);
  case Min:return conv(a->a,b->a,c2)&&conv(a->b,b->b,c2);
  case Mat:if(a->v!=b->v)return false;return conv(a->a,b->a,c2)&&conv(a->b,b->b,c2);
  case Eql:case Rwt:return conv(a->a,b->a,c2)&&conv(a->b,b->b,c2)&&conv(a->c,b->c,c2);
  default:return eq(a,b);}}
static bool qge(P g,P h,bool cl){burn();g=wnf(g,0,cl);h=wnf(h,0,cl);if(g->t==Min)return qge(g->a,h,cl)&&qge(g->b,h,cl);if(h->t==Min)return qge(g,h->a,cl)||qge(g,h->b,cl);
  if((g->t==Lab&&g->v==lQ2)||(h->t==Lab&&(h->v==lQ0||h->v==lQ1)))return true;return conv(g,h,cl);}
static bool fits(P U,P V,bool cl){burn();if(eq(U,V))return true;U=wnf(U,0,cl);V=wnf(V,0,cl);
  if(U->t==Typ&&V->t==Typ)return qge(U->a,V->a,cl);
  if(U->t==Enu&&V->t==Enu){for(int k:*U->ks)if(find(V->ks->begin(),V->ks->end(),k)==V->ks->end())return false;return true;}
  if(U->t==All&&V->t==All)return U->q==V->q&&fits(V->a,U->a,cl)&&fits(U->b,V->b,false);
  return conv(U,V,cl);}
// parser
struct Par{const char*b;size_t i,n;
  void skip(){while(i<n){if(b[i]=='#')while(i<n&&b[i]!='\n')i++;else if(isspace((unsigned char)b[i]))i++;else break;}}
  bool sees(const char*w){skip();size_t l=strlen(w);return i+l<=n&&!memcmp(b+i,w,l);}
  bool take(const char*w){if(sees(w)){i+=strlen(w);return true;}return false;}
  void eat(const char*w){if(!take(w))throw Stop{string("parse: expected ")+w+" at "+string(b+i,min(n-i,(size_t)40))};}
  string name(){skip();size_t j=i;while(j<n&&(isalnum((unsigned char)b[j])||b[j]=='_'||b[j]=='.'))j++;if(j==i)throw Stop{"parse: name at "+string(b+i,min(n-i,(size_t)40))};string s(b+i,j-i);i=j;return s;}
  int label(bool key){if(take("()"))return id("()");if(key)eat(".");return id(name());}
  int quan(){if(take("-"))return 0;if(take("+"))return 2;return 1;}
  vector<string> vs;
  P term(){skip();if(sees("∀")){i+=3;return bind(All);}if(sees("Σ")){i+=2;return bind(Sig);}if(sees("λ")){i+=2;return lam();}
    switch(b[i]){case'{':{i++;if(take("==")){eat("}");return mk(Rfl);}P a=term();if(take("==")){P c=term();eat(":");P t=term();eat("}");return mk(Eql,0,0,a,c,t);}eat(":");P t=term();eat("}");return mk(Ann,0,0,a,t);}
    case'*':{i++;if(take("(")){P q=term();eat(")");return mk(Typ,0,0,q);}if(take("2"))return mk(Typ,0,0,LAB(lQ2));eat("1");return mk(Typ,0,0,LAB(lQ1));}
    case'!':{i++;int q=quan();string k=name();eat("=");P v=term();eat(";");vs.push_back(k);P f=term();vs.pop_back();return mk(Let,q,0,v,f);}
    case'(':{i++;if(take(")"))return LAB(id("()"));return tup(true);}
    case'<':{i++;auto*ks=new vector<int>;while(!take(">")){ks->push_back(label(false));take(",");}return mk(Enu,0,0,0,0,0,ks);}
    case'.':return LAB(label(true));
    case'%':{i++;P e=term();eat(":");string x=name();eat(",");string h=name();eat("=>");vs.push_back(x);vs.push_back(h);P p=term();vs.pop_back();vs.pop_back();eat(";");P f=term();return mk(Rwt,0,0,e,p,f);}
    default:{string k=name();for(int j=vs.size()-1;j>=0;j--)if(vs[j]==k)return mk(Var,0,(int)vs.size()-1-j);return mk(Ref,0,id(k));}}}
  P bind(Tag t){int q=quan();string k=name();eat(":");P a=term();eat("->");vs.push_back(k);P c=term();vs.pop_back();return mk(t,q,0,a,c);}
  P lam(){if(take("{")){if(take("}"))return mk(Efq);if(take("(,)")){eat(":");P h=term();eat("}");return mk(Prj,0,0,h);}int k=label(true);eat(":");P h=term();eat(";");P m=term();eat("}");return mk(Mat,0,k,h,m);}
    int q=quan();string k=name();eat("=>");vs.push_back(k);P f=term();vs.pop_back();return mk(Lam,q,0,f);}
  P tup(bool top){int q=quan();P a=term();if(take(",")){P c=tup(false);return mk(Tup,q,0,a,c);}
    if(q==1){if(!top){eat(")");return a;}if(take("<&>")){P c=term();eat(")");return mk(Min,0,0,a,c);}while(!take(")")){int p=quan();P x=term();a=mk(App,p,0,a,x);}return a;}
    throw Stop{"parse: pair"};}
};
static Def*get(int k){auto i=defs.find(k);if(i!=defs.end())return &i->second;auto j=at.find(k);if(j==at.end())return 0;
  Par p{buf,j->second,blen};string n=p.name();bool o=false;p.skip();if(n=="opaque"&&buf[p.i]!=':'){o=true;p.name();}p.eat(":");P t=p.term();p.eat("=");P v=p.term();defs[k]=Def{t,v,o};return &defs[k];}
static void showto(P t,string&s,int lim,int d){if((int)s.size()>lim)return;auto q=[](int q){return q==0?"-":q==2?"+":"";};
  switch(t->t){case Var:s+="v"+to_string(d-1-t->v);break;case Ref:{string n=nm[t->v];size_t c=n.rfind("_3a_");if(c!=string::npos){size_t e=n.rfind("_2f_",c-1);size_t e2=e==string::npos||e==0?string::npos:n.rfind("_2f_",e-1);n=n.substr(e2==string::npos?(e==string::npos?0:e+4):e2+4);}s+=n;break;}
  case Ann:s+="{";showto(t->a,s,lim,d);s+=" : ..}";break;
  case Let:s+="!v"+to_string(d)+"=";showto(t->a,s,lim,d);s+="; ";showto(t->b,s,lim,d+1);break;
  case Typ:s+="*(";showto(t->a,s,lim,d);s+=")";break;case Min:s+="min(";showto(t->a,s,lim,d);s+=",";showto(t->b,s,lim,d);s+=")";break;
  case All:case Sig:s+=t->t==All?"∀":"Σ";s+=q(t->q);s+="v"+to_string(d)+":";showto(t->a,s,lim,d);s+=" -> ";showto(t->b,s,lim,d+1);break;
  case Lam:s+="λ"+string(q(t->q))+"v"+to_string(d)+"=>";showto(t->a,s,lim,d+1);break;
  case App:{vector<P> xs;P h=t;while(h->t==App){xs.push_back(h);h=h->a;}s+="(";showto(h,s,lim,d);for(int i=xs.size()-1;i>=0;i--){if(xs[i]->q==0)continue;s+=" ";showto(xs[i]->b,s,lim,d);}s+=")";break;}
  case Tup:s+="(";showto(t->a,s,lim,d);s+=", ";showto(t->b,s,lim,d);s+=")";break;case Prj:s+="λ{(,): ";showto(t->a,s,lim,d);s+="}";break;
  case Enu:s+="<";for(int k:*t->ks)s+=nm[k]+",";s+=">";break;case Lab:s+="."+nm[t->v].substr(nm[t->v].rfind("_3a_")==string::npos?0:nm[t->v].rfind("_3a_")+4);break;
  case Mat:s+="λ{."+nm[t->v]+": ";showto(t->a,s,lim,d);s+="; ";showto(t->b,s,lim,d);s+="}";break;case Efq:s+="λ{}";break;
  case Eql:s+="{";showto(t->a,s,lim,d);s+=" == ";showto(t->b,s,lim,d);s+=" : ..}";break;case Rfl:s+="{==}";break;
  case Rwt:s+="%";showto(t->a,s,lim,d);s+="; ";showto(t->c,s,lim,d);break;}}
static int depth_=0;static int LIM=600;
static string show(P t,int lim){string s;showto(t,s,lim,depth_);if((int)s.size()>lim){s.resize(lim);s+="...";}return s;}
// checker
struct En{P ty,val,z;};typedef vector<En> Ctx;
static bool LZ=getenv("LAZY")!=0;static u64 FUEL=400000000,worst=0,all_=0,SHOWN=100000;static bool anylet(const Ctx&c){for(auto&e:c)if(e.val)return true;return false;}
static P zeta0(const Ctx&c,P t){if(!anylet(c))return t;int n=c.size();auto f=[&](int i,int d,P v)->P{if(i<n&&c[n-1-i].z)return shift(c[n-1-i].z,i+1+d,0);return v;};return sub(t,0,f);}
static P zeta(const Ctx&c,P t){P r=zeta0(c,t);if(anylet(c))chg(WZ,r->sz);return r;}
static P cw(const Ctx&c,P t){fuel=FUEL;P r=wnf(zeta(c,t),0,c.empty()&&!getenv("LAZY"));u64 u=FUEL-fuel;all_+=u;return r;}
template<class F>static void rigid(const Ctx&c,F f,P a,P b,const char*what){depth_=c.size();fuel=FUEL;nil=true;bool r=false;try{r=f(a,b,c.empty()&&!LZ);}catch(Stop&s){nil=false;throw;}nil=false;all_+=FUEL-fuel;if(r)return;
  auto was=unf;u64 c0=convs;fuel=FUEL;bool out=false;double t0_=WK+WZ+WE;try{r=f(a,b,c.empty()&&!LZ);}catch(Stop&s){if(s.s!="out of fuel"){MAXB+=1ull<<28;printf("  %s STOPPED (%s) at step %llu, %llu convs\n    A %s\n    B %s\n",what,s.s.c_str(),(unsigned long long)(FUEL-fuel),(unsigned long long)(convs-c0),show(a,LIM).c_str(),show(b,LIM).c_str());
    vector<pair<u64,int>> top;for(auto&p:unf){u64 d=p.second-(was.count(p.first)?was[p.first]:0);if(d)top.push_back({d,p.first});}sort(top.rbegin(),top.rend());for(size_t i=0;i<top.size()&&i<10;i++)printf("      %llu %s\n",(unsigned long long)top[i].first,nm[top[i].second].c_str());fflush(stdout);throw;}out=true;}
  u64 u=FUEL-fuel;all_+=u;worst=max(worst,u);
  double dt_=WK+WZ+WE-t0_;if(!getenv("QUIET")&&(out||!r||u>SHOWN||dt_>1e8)){printf("  TEXT %.3gM\n",dt_/1e6);printf("  %s %s: %llu steps, %llu convs\n    A %s\n    B %s\n",what,out?"OUT OF FUEL":r?"ok":"MISMATCH",(unsigned long long)u,(unsigned long long)(convs-c0),show(a,LIM).c_str(),show(b,LIM).c_str());
    vector<pair<u64,int>> top;for(auto&p:unf){u64 d=p.second-(was.count(p.first)?was[p.first]:0);if(d)top.push_back({d,p.first});}sort(top.rbegin(),top.rend());for(size_t i=0;i<top.size()&&i<14;i++)printf("      %llu %s\n",(unsigned long long)top[i].first,nm[top[i].second].c_str());fflush(stdout);}
  if(!out&&!r)throw Stop{"mismatch"};}
static P infer(Ctx&c,P t);static void check(Ctx&c,P t,P V);
static P Tq(int l){return mk(Typ,0,0,LAB(l));}static P kindof(int q,P K){return q==0?Tq(lQ1):q==1?K:Tq(lQ2);}
static P QSet(){return mk(Enu,0,0,0,0,0,new vector<int>{lQ0,lQ1,lQ2});}
static void need(bool b,const char*s){if(!b)throw Stop{s};}
static void fit(Ctx&c,P U,P V){U=zeta(c,U);V=zeta(c,V);rigid(c,[](P a,P b,bool cl){return fits(a,b,cl);},U,V,"fit");}
static P infer(Ctx&c,P t){switch(t->t){
  case Var:{int n=c.size();need(t->v<n,"unbound");P r_=shift(c[n-1-t->v].ty,t->v+1,0);WK+=r_->sz;return r_;}
  case Ref:{Def*d=get(t->v);if(!d)throw Stop{"unknown def "+nm[t->v]};return d->T_;}
  case Ann:check(c,t->b,Tq(lQ1));check(c,t->a,t->b);return t->b;
  case Typ:check(c,t->a,QSet());return Tq(lQ1);
  case Min:check(c,t->a,QSet());check(c,t->b,QSet());return QSet();
  case All:check(c,t->a,kindof(t->q,Tq(lQ1)));c.push_back({t->a,0,0});check(c,t->b,Tq(lQ1));c.pop_back();return Tq(lQ1);
  case App:{P F=infer(c,t->a);F=cw(c,F);if(F->t!=All){depth_=c.size();throw Stop{"a function: "+show(F)};}need(F->q==t->q,"quantity");check(c,t->b,F->a);P x=takes(t->b)?mk(Ann,0,0,t->b,F->a):t->b;return inst(F->b,x);}
  case Enu:return Tq(lQ2);
  case Eql:check(c,t->c,Tq(lQ1));check(c,t->a,t->c);check(c,t->b,t->c);return Tq(lQ2);
  default:depth_=c.size();throw Stop{"an annotated term: "+show(t)};}}
static void check(Ctx&c,P t,P V){switch(t->t){
  case Let:{P U=cw(c,infer(c,t->a));if(t->q==2)check(c,U,Tq(lQ2));c.push_back({U,t->a,zeta(c,t->a)});check(c,t->b,shift(V,1,0));c.pop_back();return;}
  case Lam:{P W=cw(c,V);need(W->t==All,"a function type");P A=cw(c,W->a);need((W->q>0)==(t->q>0),"liveness");if(t->q==2)check(c,A,Tq(lQ2));c.push_back({A,0,0});check(c,t->a,W->b);c.pop_back();return;}
  case Sig:{P W=cw(c,V);need(W->t==Typ,"a kind");check(c,t->a,kindof(t->q,W));c.push_back({t->a,0,0});check(c,t->b,mk(Typ,0,0,shift(W->a,1,0)));c.pop_back();return;}
  case Tup:{P W=cw(c,V);if(W->t!=Sig)throw Stop{"a sigma "+show(W)};need(W->q==t->q,"field");check(c,t->a,W->a);check(c,t->b,inst(W->b,t->a));return;}
  case Lab:{P W=cw(c,V);need(W->t==Enu,"an enum");need(find(W->ks->begin(),W->ks->end(),t->v)!=W->ks->end(),"a label");return;}
  case Prj:{P W=cw(c,V);need(W->t==All,"fn");P D=cw(c,W->a);need(D->t==Sig,"a sigma dom");int r=D->q;P pr=mk(Tup,r,0,mk(Var,0,1),mk(Var,0,0));
    auto g=[&](int i,int d,P){return i==0?shift(pr,d,0):mk(Var,0,i+1+d);};P Q=sub(W->b,0,g);int fq=r==0?0:r==1?W->q:2;check(c,t->a,mk(All,fq,0,D->a,mk(All,W->q,0,D->b,Q)));return;}
  case Mat:{P W=cw(c,V);need(W->t==All,"fn");P D=cw(c,W->a);need(D->t==Enu,"enum dom");auto*ks=new vector<int>;bool has=false;for(int k:*D->ks)if(k==t->v&&!has)has=true;else ks->push_back(k);need(has,"label in enum");
    check(c,t->a,inst(W->b,LAB(t->v)));check(c,t->b,mk(All,W->q,0,mk(Enu,0,0,0,0,0,ks),W->b));return;}
  case Efq:{P W=cw(c,V);need(W->t==All,"fn");P D=cw(c,W->a);need(D->t==Enu&&D->ks->empty(),"empty enum");return;}
  case Rfl:{P W=cw(c,V);if(W->t!=Eql)throw Stop{"an equation: "+show(W)};rigid(c,[](P a,P b,bool cl){return conv(a,b,cl);},W->a,W->b,"rfl");return;}
  case Rwt:{P E=cw(c,infer(c,t->a));need(E->t==Eql,"an equation");P A=E->c;c.push_back({A,0,0});c.push_back({mk(Eql,0,0,shift(E->a,1,0),mk(Var,0,0),shift(A,1,0)),0,0});check(c,t->b,Tq(lQ1));c.pop_back();c.pop_back();
    fit(c,inst(inst(t->b,shift(t->a,1,0)),E->b),V);check(c,t->c,inst(inst(t->b,mk(Rfl)),E->a));return;}
  case App:if(t->b->t==Var&&node(t)){P A=infer(c,t->b);int v=t->b->v;auto g=[&](int i,int d,P){return mk(Var,0,(i==v?0:i+1)+d);};P Q=sub(V,0,g);check(c,t->a,mk(All,t->q,0,A,Q));return;}
  default:{P U=infer(c,t);fit(c,U,V);return;}}}
static int AC;static char**AV;
static void*go(void*){lQ0=id("Q0");lQ1=id("Q1");lQ2=id("Q2");int fd=open(AV[1],O_RDONLY);struct stat s;fstat(fd,&s);blen=s.st_size;buf=(char*)mmap(0,blen,PROT_READ,MAP_PRIVATE,fd,0);
  FUEL=strtoull(AV[2],0,10);if(getenv("SHOWN"))SHOWN=strtoull(getenv("SHOWN"),0,10);if(getenv("LIM"))LIM=atoi(getenv("LIM"));
  vector<int> order;for(size_t i=0;i<blen;){char ch=buf[i];if(ch!=' '&&ch!='\n'){size_t j=i;while(buf[j]!=' ')j++;string n(buf+i,j-i);if(n=="opaque"){size_t k=j+1;j=k;while(buf[j]!=' ')j++;n=string(buf+k,j-k);}int k=id(n);if(!at.count(k)){at[k]=i;order.push_back(k);}}
    char*e=(char*)memchr(buf+i,'\n',blen-i);if(!e)break;i=e-buf+1;}
  if(getenv("NAMES")){MAXB=(size_t)(getenv("GB")?atof(getenv("GB")):4)*(1ull<<30);FILE*f=fopen(getenv("NAMES"),"r");char b[4096];while(fscanf(f,"%4095s",b)==1){fflush(stdout);pid_t p=fork();if(p==0){alarm(getenv("SECS")?atoi(getenv("SECS")):60);int o=id(b);all_=0;worst=0;WK=WZ=WE=BIG=0;auto t0=chrono::steady_clock::now();string res="ok";
      try{Def*d=get(o);clear_=d&&d->o;Ctx c;check(c,d->T_,Tq(lQ1));check(c,d->v,d->T_);}catch(Stop&e){res="STOP "+e.s.substr(0,300)+" at step "+to_string(FUEL-fuel)+" of the comparison";}
      double t=chrono::duration<double>(chrono::steady_clock::now()-t0).count();printf("= %s: %s, %llu in all, %llu worst, %.2f s, %zu MB, text %.0fM = sub %.0f let %.0f eq %.0f, big %.2fM\n",b,res.c_str(),(unsigned long long)all_,(unsigned long long)worst,t,total>>20,(WK+WZ+WE)/1e6,WK/1e6,WZ/1e6,WE/1e6,BIG/1e6);fflush(stdout);_exit(0);}
      int st;waitpid(p,&st,0);if(st)printf("= %s: DIED %d (time)\n",b,st);}puts("end");return 0;}
  if(getenv("ALL")){int step=atoi(getenv("ALL"));size_t from=getenv("FROM")?atoi(getenv("FROM")):0,upto=getenv("TO")?atoi(getenv("TO")):order.size();MAXB=(getenv("GB")?atoll(getenv("GB")):3ull)<<30;
    size_t*at_=(size_t*)mmap(0,4096,PROT_READ|PROT_WRITE,MAP_SHARED|MAP_ANONYMOUS,-1,0);
    for(size_t i=from;i<min(order.size(),upto);i=*at_+1){*at_=i;pid_t p=fork();if(p==0){for(size_t k=i;k<min(order.size(),i+step)&&total<(512u<<20);k++){*at_=k;int o=order[k];all_=0;worst=0;WK=WZ=WE=BIG=0;auto t0=chrono::steady_clock::now();string res="ok";
      try{Def*d=get(o);clear_=d&&d->o;Ctx c;check(c,d->T_,Tq(lQ1));check(c,d->v,d->T_);}catch(Stop&e){res="STOP "+e.s.substr(0,300)+" at step "+to_string(FUEL-fuel)+" of the comparison";}
      double t=chrono::duration<double>(chrono::steady_clock::now()-t0).count();if(getenv("QUIET")||res!="ok"||all_>SHOWN||WK+WZ+WE>5e7)printf("%zu %s: %s, %llu in all, %llu worst, %.2f s, %zu MB, text %.0fM = sub %.0f let %.0f eq %.0f, big %.2fM\n",k,nm[o].c_str(),res.c_str(),(unsigned long long)all_,(unsigned long long)worst,t,total>>20,(WK+WZ+WE)/1e6,WK/1e6,WZ/1e6,WE/1e6,BIG/1e6);fflush(stdout);}
      _exit(0);}int st;waitpid(p,&st,0);if(st)printf("PIECE %zu died %d\n",i,st);fflush(stdout);}
    puts("end");return 0;}
  int bad=0,cnt=0;vector<pair<u64,string>> tops;for(int a=3;a<AC;a++){regex re(AV[a]);for(int k:order)if(regex_search(nm[k],re)){string n=nm[k];cnt++;all_=0;worst=0;WK=WZ=WE=BIG=0;auto t0=chrono::steady_clock::now();string res="ok";
    try{Def*d=get(k);clear_=d&&d->o;Ctx c;check(c,d->T_,Tq(lQ1));check(c,d->v,d->T_);}catch(Stop&e){res="STOP "+e.s;bad++;}
    double t=chrono::duration<double>(chrono::steady_clock::now()-t0).count();if(res!="ok"||all_>SHOWN||WK+WZ+WE>5e7||getenv("EACH"))printf("%s: %s, %llu steps in all, %llu in the worst, %.2f s, %zu MB, text %.0fM = sub %.0f let %.0f eq %.0f, big %.2fM\n",n.c_str(),res.c_str(),(unsigned long long)all_,(unsigned long long)worst,t,total>>20,(WK+WZ+WE)/1e6,WK/1e6,WZ/1e6,WE/1e6,BIG/1e6);fflush(stdout);}}
  printf("%d defs, %d bad\n",cnt,bad);return 0;}
int main(int c,char**v){AC=c;AV=v;pthread_attr_t a;pthread_attr_init(&a);pthread_attr_setstacksize(&a,4ull<<30);pthread_t t;if(pthread_create(&t,&a,go,0)){puts("no thread");return 1;}pthread_join(t,0);return 0;}
