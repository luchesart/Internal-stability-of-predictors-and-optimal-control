/* Generate rational witnesses for the MIACE level comparisons.
   No floating point result is trusted by the integer checker.
   Build with gcc -O3 -std=gnu11 solver.c -o solver
   Then run ./solver 1 1024 > trials.txt
*/
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>

typedef __float128 real;
#define SCALE 1.0e22Q
typedef struct {real r,s,t;} elim;
static int gen(int j, real *x, elim *n) {
    /* x stores 1 minus the phase. Corrections refer to the phase. */
    x[0]=1;
    for (int k=1; k<j; ++k) x[k]=0.5Q/(k+1);
    x[j]=x[j+1]=0;
    real p=4.0Q/j/j;
    int it;
    for (it=0; it<32; ++it) {
        real dp=0;
        for(int i=1;i<=j;i++){
            real a=x[i-1],d=x[i],h=x[i+1];
            real f=3*(a-d)+(a-3)*(a*a)+(2*d-3)*(d*d)+h*(h*h)-p;
            real l=-3*(1-a)*(1-a);
            real w=1-l*n[i-1].s;
            real m=f+l*n[i-1].t;
            if(i==j) dp=m/w;
            else{
                real z=1/(3+6*d*(1-d)+l*n[i-1].r);
                n[i]=(elim){3*h*h*z,w*z,-m*z};
            }
        }
        p+=dp;
        real dx=0;
        for(int i=j-1;i>=1;i--){
            dx=n[i].r*dx+n[i].s*dp+n[i].t;
            x[i]-=dx;
        }
        if (__builtin_fabsq(dp)<1.0e-27Q) break;
    }
    if(it>=32){fprintf(stderr,"did not converge j=%d\n",j);return 1;}
    printf("%d 0",j);
    for(int k=1;k<=j+1;k++) {
        unsigned __int128 z=(unsigned __int128)((1-x[k])*SCALE+0.5Q);
        printf(" %llu%011llu000000000000000000",(unsigned long long)(z/100000000000ULL),(unsigned long long)(z%100000000000ULL));
    }
    puts("");
    return 0;
}
int main(int argc,char **argv){
    if(argc!=3) return 2;
    int lo=atoi(argv[1]), hi=atoi(argv[2]);
    if(lo<1 || hi<lo || hi>1000000) return 2;
    real *x=calloc(hi+2,sizeof(*x));
    elim *n=calloc(hi+2,sizeof(*n));
    if(!x||!n)return 3;
    for(int j=lo;j<=hi;++j) if(gen(j,x,n))return 1;
    free(x); free(n);
    return 0;
}
