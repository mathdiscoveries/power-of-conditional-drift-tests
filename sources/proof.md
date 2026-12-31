# Proof

The statement proved is the one in `target.md`; its notation is used throughout. `verify.py` checks finite instances only, and nothing below depends on it.

**Conventions.** P_0 is the law P_tau at tau=0: all signs S_{1-m},...,S_n are iid fair, and the R_t are iid nu_N, independent of the signs. Write lambda_N=n/D and x̂_t=X_t/sqrt(v_N). V_t is the number of i with 1<=i<t and W_i=W_t, so |T_t|<=V_t. C denotes a constant that may change from line to line. In (B) and (C) limits are along the given sequence. Then h->infinity, so n^2>=2Dh>=D eventually, that is n>=2^{m/2}, and hence m^k/n->0 for every fixed k. Also n/h=2D/(n-1), so min(n,h)/h is bounded away from 0 when lambda<infinity and min(n,h)=n eventually when lambda=infinity.

Signs under P_tau: by integrating out H, the sign path has probability 2^{-m} prod_w E_H prod_{t:W_t=w}(1+theta H S_t)/2, a polynomial in theta. So power curves are continuous. For theta<1, d_t=theta tanh(T_t atanh theta); for theta=1 fix the version d_t=sign(T_t). In all cases d_t is a function of the past signs, |d_t|<=theta, d_t=0 if T_t=0, and given the past S_t has mean d_t and is independent of R_t~nu_N.

---

## Part (A)

Fix r in R_N and put c_t=rho_N sqrt(v_N)|d_t|=E[R]|d_t|, p_t=c_t/(r+c_t). Let K_t be the P_tau-kernel of X_t given the past, defined at every past through the version of d_t above. Let Q have the same initial-sign law and the kernels

    K'_t=(1-p_t)K_t+p_t delta_{-sign(d_t) r}   (K'_t=K_t if d_t=0).

*Q is a martingale law.* Magnitudes stay in R_N, the conditional second moment is at most v_N+r^2, and the conditional mean is (1-p_t)sign(d_t)c_t-p_t sign(d_t) r = sign(d_t)[c_t-p_t(r+c_t)]=0.

*Domination.* K'_t>=(1-p_t)K_t, so Q(d omega)>=prod_t(1-p_t(omega)) P_tau(d omega). Hence for phi in [0,1] with E_Q phi<=alpha,

    alpha >= E_Q phi >= E_{P_tau}[phi prod(1-p_t)] >= E_{P_tau}phi - E_{P_tau}[1-prod(1-p_t)],

and 1-prod(1-p_t)<=min(1,sum p_t). This is the inequality in (A). (Taking phi to be an indicator without the level condition gives the total variation bound.)

*Infinite M_N.* A level-alpha test has expectation at most alpha under every martingale law, since those are null laws. Let r->infinity in R_N with m,n,tau fixed: p_t(r)->0, and dominated convergence gives E_{P_tau}phi<=alpha. The constant test alpha gives equality, so beta_N(tau)=alpha. QED (A)

---

## 1. The word walk under fair signs

All probabilities in this section are under P_0. A word equality W_i=W_t with i<t means S_{t-m+k}=S_{i-m+k} for k=0,...,m-1. Revealing bits in time order, each equation forces the bit with the larger index, so P(W_i=W_t | S_l, l<t-m)=1/D (1.0). In particular P(W_i=W_t)=1/D.

**Lemma 1 (clusters).** Let P be a set of k+1 times. Split it, in increasing order, into clusters: consecutive elements belong to the same cluster iff their gap is <=m. Let c be the number of clusters. If c=k+1, then P(all words W_p, p in P, are equal)=D^{-k}. If c<=k, this probability is at most D^{-c}. If in addition c=k+1 and signs s_p are prescribed at all p in P except the largest, the probability that the words are equal and S_p=s_p at those times is (2D)^{-k}.

*Proof.* If all gaps exceed m, the blocks [p-m,p] (words together with emitted signs) are disjoint, giving the first and last claims. If c<=k, take consecutive p<q in one cluster and one representative r of each other cluster. No representative lies in [p-m,q+m], so the windows [r-m,r-1] are disjoint from [p-m,q-1] and from each other. The c-1 words W_r are therefore iid uniform and independent of (W_p,W_q). So the probability is at most P(W_p=W_q)D^{-(c-1)}=D^{-c}. QED

The number of (k+1)-sets in {1,...,n} containing a given time t and having c clusters is at most C_k n^{c-1}m^{k+1-c}. (1.1)

**Lemma 2 (first moments).** For every integer n' with 0<=n'<=n, E sum_{t=1}^{n'}V_t=n'(n'-1)/(2D), and |E sum_{t=1}^{n'}T_t^2-n'(n'-1)/(2D)|<=2nm^2/D. Hence for each x in [0,1]

    E sum_{t<=nx}T_t^2/h -> x^2,   E sum_{t<=nx}V_t/h -> x^2.   (1.2)

*Proof.* For n' in {0,1} both sums are zero and n'(n'-1)/(2D)=0. For 2<=n'<=n, there are n'(n'-1)/2 pairs 1<=i<t<=n' and each satisfies P(W_i=W_t)=1/D, giving the first claim. Next, T_t^2=V_t+2 sum_{i<j<t}S_iS_j 1{W_i=W_j=W_t}. If t-j>m, the bit S_j enters none of the three words; if t-j<=m but j-i>m, the bit S_i enters none of them. In both cases the expectation is zero, because flipping that bit reverses the product. At most m^2 pairs (i,j) remain for each t<=n', each contributing at most 1/D in absolute value, so the total cross-term expectation is bounded in absolute value by 2n'm^2/D<=2nm^2/D. Applying these bounds to the integer n'=floor(nx) in {0,...,n} gives n'(n'-1)/(2Dh)=n'(n'-1)/(n(n-1))->x^2 and nm^2/(Dh)=2m^2/(n-1)->0, yielding (1.2). QED

**Lemma 3 (coincidence count).** Pi_x=sum_{t<=nx}V_t satisfies Pi_x/h->x^2 in probability.

*Proof.* Let x>0, and consider P(W_i=W_t, W_{i'}=W_{t'}) for i<t, i'<t', t'<=t. Put g=t-i, g'=t'-i', r=t-t'.

(a) r>=m. The second event depends on bits before t'<=t-m, so by (1.0) the probability is D^{-2}.

(b) r<m and g=g'. The equations are S_{k+g}=S_k for m+r consecutive k, so the probability is D^{-1}2^{-r}.

(c) r<m, g≠g', both gaps >2m. The windows of W_t,W_{t'} lie in [t-2m+1,t-1], and those of W_i,W_{i'} lie strictly below t-2m. So the equations form a bipartite graph between low and high bits, in which each bit has at most one edge of type g and at most one of type g'. A path starting from a high bit alternates between the types and moves by g'-g≠0, always with the same sign, every two steps; the same holds from a low bit. So there are no cycles, the 2m equations are independent, and the probability is D^{-2}.

(d) r<m, one gap <=2m, the other >4m. The equations of the short gap involve only bits within 3m of its own endpoint. If g<=2m<4m<g', these bits lie in [t-3m,t-1], as does the window of W_{t'}, while the window of W_{i'} lies below t'-4m<=t-4m. If g'<=2m<4m<g, the short-gap bits lie in [t'-3m,t'-1], and the window of W_i lies below t-4m<t'-3m and is disjoint from that of W_t. Either way, one word is uniform and independent of everything else involved, so the probability is D^{-2}.

(e) r<m, min(g,g')<=2m, max(g,g')<=4m. There are at most 16nm^3 such configurations, each with probability at most 1/D.

Cases (a), (c), (d) contribute, over both orders of t,t', at most (number of pairs)^2D^{-2}=(E Pi_x)^2. Case (b) contributes at most 4E Pi_x, and case (e) at most 32nm^3/D. So Var(Pi_x)<=4h+32nm^3/D. Since h->infinity and nm^3/(Dh^2)=2m^3/((n-1)h)->0, Var(Pi_x/h)->0, and Lemma 2 gives the mean. QED

**Lemma 4 (clocks).** In P_0-probability, for every x in [0,1]:

1. lambda=0: h^{-1}sum_{t<=nx}1{|T_t|=1}->x^2.
2. 0<lambda<infinity: h^{-1}sum_{t<=nx}j^2 1{|T_t|=j}->A_j(x) for every j>=1.
3. In all regimes h^{-1}sum_{t<=nx}T_t^2->x^2, also in L^1.

Moreover the following tails are negligible:

* lambda=0: h^{-1}E sum_{t<=n}T_t^2 1{|T_t|>=2}->0;
* 0<lambda<infinity: lim_{J}limsup_N h^{-1}E sum_{t<=n}T_t^2 1{|T_t|>J}=0;
* lambda=infinity: lim_{K}limsup_N h^{-1}E sum_{t<=n}T_t^2 1{|T_t|>K sqrt(lambda_N)}=0.

*Principle.* If F_N>=0, F_N>=a-o_P(1) and limsup E F_N<=a, then F_N->a in L^1: (F_N-a)^- is bounded and tends to 0 in probability, and E(F_N-a)^+ = E(F_N-a)+E(F_N-a)^-.

*Case lambda=0.* By Lemma 1 and (1.1), E V_t(V_t-1)<=C(n^2D^{-2}+nmD^{-2}+m^2D^{-1}), so h^{-1}E sum V_t(V_t-1)<=C(lambda_N+m/D+m^2/n)->0. When V_t=1, |T_t|=1; when V_t=0, T_t=0. Hence |sum 1{|T_t|=1}-sum V_t|<=2 sum V_t(V_t-1), and Lemma 3 gives item 1. As sum T_t^2>=sum 1{|T_t|=1}, the principle with (1.2) gives item 3, and subtracting expectations gives the tail (1{|T_t|=1} sums converge in L^1 too, being dominated by the L^1-convergent sum T_t^2).

*Case 0<lambda<infinity.* First, let t/n->y in (0,1], and let N^+,N^- count the previous visits to W_t with S_i=+1,-1. The mixed factorial moment E[(N^+)_a(N^-)_b], k=a+b, is a sum over ordered k-tuples of distinct times i<t. Tuples with all gaps (including the one to t) >m number t^k(1+o(1)) and have probability (2D)^{-k} each. By Lemma 1 and (1.1) the others contribute at most C sum_{c<=k}n^{c-1}m^{k+1-c}D^{-c}<=C m^k/D->0. So the moments converge to (lambda y/2)^{a+b}, those of two independent Poisson(lambda y/2) variables, which are determined by their moments. Therefore P(|T_t|=j)->P(|U_{lambda y}|=j), and by bounded convergence E F/n->∫_0^x P(|U_{lambda y}|=j)dy for F=sum_{t<=nx}1{|T_t|=j}.

Second, Var(F/n)->0 by the Efron-Stein inequality. Replace one sign S_i by an independent copy; primes denote the new path. T_t is unchanged for t<=i. For t>i+m, W_t is unchanged, and T_t can change only if W_t is one of the words W_l,W'_l with i<=l<=i+m, 1<=l<=n. The number of times t outside [i,i+m] at which a given word occurs is the same on both paths. Hence |F-F'|<=m+sum_{l}(2+V̄_l+V̄'_l), where V̄_l is the number of times s≠l in {1,...,n} with W_s=W_l, and V̄'_l is its analogue on the new path, with the same law. By Lemma 1 and (1.1), E V̄_l^2 is bounded, so E(F-F')^2<=Cm^2 and Var(F)<=C(n+m)m^2=o(n^2). As j^2 n/h->2j^2/lambda, item 2 follows.

Third, sum_j A_j(x)=(2/lambda)∫_0^x E U_{lambda y}^2 dy=(2/lambda)∫_0^x lambda y dy=x^2. So for each J, sum T_t^2/h>=sum_{j<=J}A_j(x)-o_P(1); letting J->infinity and using the principle gives item 3. The sum over |T_t|<=J is at most J^2n/h, hence bounded, so its expectation converges to sum_{j<=J}A_j(1), and the tail expectation converges to 1-sum_{j<=J}A_j(1).

*Case lambda=infinity.* Realise P_0 as follows. Give each word w an independent sequence (xi_{w,k})_{k>=1} of iid fair signs, and let S_t be the first unused entry of the sequence of W_t. Given the past, S_t is fair, so this is the law P_0. Put s_{w,k}=xi_{w,1}+...+xi_{w,k} and let N_w be the number of t<=n'=floor(nx) with W_t=w, x>0. For every f, sum_{t<=n'}f(T_t)=sum_w sum_{k<N_w}f(s_{w,k}). Since P(W_s=W_t)=1/D for s≠t,

    sum_w E(N_w-n'/D)^2 = n'+n'(n'-1)/D-n'^2/D <= n'.

So for e in (0,1) the expected number of w with N_w<(1-e)n'/D is at most D·D/(e^2n')=o(D). Let k_0=floor((1-e)n'/D) and Y_w=sum_{k<k_0}s_{w,k}^2 1{|s_{w,k}|<=K sqrt(lambda_N)}. These are iid over w. Since E s_k^2=k and E s_k^4<=3k^2, E Y_w>=k_0(k_0-1)/2-k_0^3/(K^2 lambda_N) and E Y_w^2<=3k_0^4. By Chebyshev, sum_wY_w=D E Y_w+O_P(D^{1/2}lambda_N^2). The words in the exceptional set B contribute at most |B|^{1/2}(sum Y_w^2)^{1/2}=o_P(D lambda_N^2). As D lambda_N^2/(2h)->1, and as the sums over k<N_w are nondecreasing in N_w,

    h^{-1}sum_{t<=nx}T_t^2 1{|T_t|<=K sqrt(lambda_N)} >= (1-e)^2x^2-2x^3/K^2-o_P(1).

Letting e->0 and K->infinity and applying the principle gives item 3. At x=1 the display gives liminf E(truncated sum)/h>=1-2/K^2, so the tail expectation is at most 2/K^2+o(1). QED

---

## 2. The likelihood ratio

For theta<1, dP_tau/dP_0=L_{N,tau}=prod_{t<=n}(1+d_tS_t). Let Y_N=h^{-1/2}sum_{t<=n}T_tS_t.

**Lemma 5.** Let m,n,h->infinity, n/D->lambda in [0,infinity], and tau_N->tau in [0,infinity). Then under P_0, L_{N,tau_N}=exp(tau Y_N-tau^2/2)+o_P(1) and Y_N converges in law to N(0,1). The L_{N,tau_N} are uniformly integrable, so any sequence of events with P_0-probability tending to 0 has P_{tau_N}-probability tending to 0.

*Proof.* Here theta^2=tau_N/sqrt(h)->0. For theta<=1/2, |atanh theta-theta|<=2theta^3 and |d_t|<=2theta^2|T_t| (2.1). Truncate at |T_t|<=J if lambda<infinity and at |T_t|<=K sqrt(lambda_N) if lambda=infinity. On the truncated range theta|T_t|->0 uniformly, because theta^2 lambda_N=tau_N lambda_N/sqrt(h) and lambda_N/sqrt(h)=(n/D)sqrt(2D/(n(n-1)))<=2 sqrt(2/D)->0. So there d_t=theta^2T_t(1+o(1)) uniformly. With (2.1) off the range and the tails of Lemma 4,

    sum_t (d_t-tau_N T_t/sqrt(h))^2 -> 0 in L^1.

Since E_0[S_t | past]=0, sum d_tS_t=tau Y_N+o_P(1), and sum d_t^2->tau^2 in probability by Lemma 4(3). Because |d_t|<=theta->0, log(1+d_tS_t)=d_tS_t-d_t^2/2+O(|d_t|^3) with sum|d_t|^3<=theta sum d_t^2->0. This is the expansion. For the limit law, the truncated version of Y_N is a sum of martingale differences bounded by a deterministic null sequence (J/sqrt(h), or K sqrt(lambda_N/h)<=2K/sqrt(n)), whose conditional variances converge up to an error that vanishes as J,K->infinity; the martingale central limit theorem applies. Finally L_{N,tau_N}>=0 has mean 1 and converges in law to exp(tau Y-tau^2/2), Y~N(0,1), which has mean 1. Hence it is uniformly integrable, which gives the last claim. QED

---

## Part (B)

Fix a finite T>=0. Since h->infinity, we have T<=sqrt(h) eventually, and since [0,T] is nonempty we may choose tau_N in [0,T] with beta_N(tau_N)-alpha>=sup_{0<=tau<=T}(beta_N(tau)-alpha)-1/N. Since beta_N>=alpha, it suffices to show beta_N(tau_N)->alpha along any subsequence with tau_N->tau. Choose r_N in R_N with r_N/sqrt(v_N min(n,h))->infinity, which is possible because M_N is the supremum of R_N. Since rho_N<=1, p_t(r_N)<=sqrt(v_N)|d_t|/r_N, and by (2.1) sum|d_t|<=2 tau_N h^{-1/2} sum|T_t|.

By (1.2), E_0 sum T_t^2<=Ch. As |T_t|<=T_t^2, h^{-1/2}sum|T_t|=O_P(h^{1/2}) under P_0. By Cauchy-Schwarz, h^{-1/2}sum|T_t|<=(n sum T_t^2/h)^{1/2}=O_P(n^{1/2}). So under P_0, sum_t p_t(r_N)=O_P(sqrt(v_N min(n,h))/r_N)->0 in probability. By Lemma 5 the same holds under P_{tau_N}, so E_{P_{tau_N}}min(1,sum p_t(r_N))->0 by bounded convergence. Part (A) gives beta_N(tau_N)->alpha. QED (B)

---

## 3. Central limit theorem for the price and sign scores

From here on the hypotheses of (C) hold. Then rho_N->rho in (0,1), and sigma_N=sqrt(1-rho_N^2)->sigma>0. The tail condition says that x̂_t^2 is uniformly integrable in N under nu_N. Put

    ê_t=(S_t-rho_N x̂_t)/sigma_N.

Under P_0, given the past, x̂_t and ê_t have mean zero, variance one and zero covariance, because E[S_tx̂_t]=rho_N. Also S_t=rho_N x̂_t+sigma_N ê_t, and ê_t^2<=2(1+x̂_t^2)/sigma_N^2 is uniformly integrable.

**Weights.** Let 𝒥 be the channel set: {1,2,...} if 0<lambda<infinity, {1} otherwise. For lambda<infinity put a_{j,t}=h^{-1/2}T_t1{|T_t|=j}. For lambda=infinity put a_{1,t}=h^{-1/2}T_t1{|T_t|<=K_N sqrt(lambda_N)} with

    K_N=min(n^{1/4},(n v_N/M_N^2)^{1/4}).

In this case min(n,h)=n eventually, so K_N->infinity. The a_{j,t} depend on the past only, at each t at most one is nonzero, and for channels j<=J, |a_{j,t}|<=a*_N with a*_N=J h^{-1/2} (lambda<infinity) or a*_N=2K_N n^{-1/2} (lambda=infinity), since lambda_N/h=2/(n-1). In both cases a*_N->0. By Lemma 4,

    sum_{t<=nx}a_{j,t}^2 -> A_j(x) in P_0-probability for every x, and sup_N E_0 sum_{t<=n}a_{j,t}^2<infinity;   (3.1)

the convergence is uniform in x because the sums are monotone and A_j is continuous.

**Lemma 6 (weak law).** Let q_t>=0 depend on the past only, with max_{1<=t<=n} q_t<=eps_N->0 (deterministic) and E_0 sum_{t=1}^n q_t<=C. Let xi_t be functions of (S_t,R_t) with mean zero under P_0 that are uniformly integrable over the whole array, i.e., lim_{K->infinity} sup_N max_{1<=t<=n} E_0[|xi_t| 1{|xi_t|>K}]=0 (in particular, this holds whenever xi_t has a common law across 1<=t<=n within each row N that is uniformly integrable in N). Then sum_{t=1}^n q_t xi_t->0 in P_0-probability.

*Proof.* For K>0 split xi_t=xi_t^{(K)}+r_t^{(K)}, where xi_t^{(K)}=xi_t 1{|xi_t|<=K}-E_0[xi_t 1{|xi_t|<=K}] and r_t^{(K)}=xi_t 1{|xi_t|>K}-E_0[xi_t 1{|xi_t|>K}]. Since (S_t,R_t) is independent of the past under P_0, the terms q_t xi_t^{(K)} are uncorrelated martingale differences with Var_0(xi_t^{(K)})<=E_0[xi_t^2 1{|xi_t|<=K}]<=K^2, so the first sum has variance at most K^2 E_0 sum_{t=1}^n q_t^2<=K^2 eps_N C. For the remainder, E_0|r_t^{(K)}|<=2 E_0[|xi_t| 1{|xi_t|>K}], so independence of q_t and r_t^{(K)} gives E_0|sum_{t=1}^n q_t r_t^{(K)}|<=sum_{t=1}^n E_0[q_t] E_0|r_t^{(K)}|<=2C sup_N max_{1<=t<=n} E_0[|xi_t| 1{|xi_t|>K}]. Let N->infinity, then K->infinity. QED

Only second moments of x̂_t are used when this is applied with xi_t=x̂_t^2-1, and in every application below each xi_t is the same function of (S_t,R_t) across 1<=t<=n within row N (hence identically distributed within each row) and is dominated by a constant multiple of 1+x̂_t^2, so the array uniform integrability hypothesis holds.

**Lemma 7.** Let B^N_j(x)=sum_{t<=nx}a_{j,t}x̂_t and C^N_j(x)=sum_{t<=nx}a_{j,t}ê_t. Under P_0, for each finite set of channels, (B^N_j,C^N_j)_j converges in law in D[0,1] to (B_j,C_j)_j. Moreover, jointly, for every bounded sequence tau_N->tau, L_{N,tau_N} converges to L_tau.

*Proof.* These are martingales. The brackets converge to A_j(x) by (3.1), and all cross brackets vanish: different channels are never active together, and x̂_t,ê_t are uncorrelated. The conditional Lindeberg condition holds because sum_t a_{j,t}^2E[x̂_t^2 1{|a_{j,t}x̂_t|>eps}]<=sum_t a_{j,t}^2·sup_t E[x̂_t^2 1{x̂_t^2>(eps/a*_N)^2}]->0, and likewise for ê. The functional martingale central limit theorem gives a continuous Gaussian limit with independent increments and the stated brackets. Next, Y_N=sum_{j<=J}(rho_NB^N_j(1)+sigma_NC^N_j(1))+rest, where E_0(rest)^2 is at most h^{-1}E_0 sum T_t^2 over the discarded values of |T_t|. By Lemma 4 this vanishes as N->infinity and then J->infinity (for lambda=infinity, as N->infinity, because K_N->infinity). So Y_N->Y jointly with the processes, and Lemma 5 finishes the proof. QED

---

## 4. Outer inclusion

**Proposition 8.** Let phi_N be level-alpha tests. Every subsequence has a further subsequence along which the power curves converge, uniformly on compact sets, to a curve in A^G_{lambda,rho}.

*Proof.* Under P_0, the vector (phi_N, (B^N_j(x),C^N_j(x)) for j in 𝒥 and rational x) is tight in a countable product. Pass to a subsequence along which it converges in law to (phi,(B_j(x),C_j(x))), and let f=E[phi | B,C]. Then 0<=f<=1, and f is a measurable function of the paths, which are determined by their values at rational times.

*Power.* Let tau_N->tau. By Lemma 7, L_{N,tau_N} converges jointly with phi_N to L_tau (its limit is a function of the limiting processes), and it is uniformly integrable. So E_{P_{tau_N}}phi_N=E_0[phi_NL_{N,tau_N}]->E[phi L_tau]=E_G[fL_tau]. Since tau_N->tau was arbitrary (and tau_N<=sqrt(h) eventually) and the limit is continuous in tau, convergence is uniform on compact sets.

*Constraints.* Let u,w be simple fields with |u_j|<=c_j, vanishing outside channels j<=J, with partition 0=x_0<...<x_L=1. Let u_{j,l}^N,w_{j,l}^N be their coefficient functions on (x_l,x_{l+1}], evaluated at (B^N,C^N) in place of (B,C). They are bounded and, for t in (nx_l,nx_{l+1}], depend on the past of t only. Choose deterministic k_N->infinity with sqrt(k_N)a*_N->0. Let

    x̃_t=x̂_t1{x̂_t^2<=k_N},  s_N=E_0x̃_t^2,  ẽ_t=(S_t-(rho_N/s_N)x̃_t)/sigma_N.

By uniform integrability s_N->1 and s_N<=1, and E_0(x̃_t-x̂_t)^2+E_0(ẽ_t-ê_t)^2->0. Define g_t=sum_j a_{j,t}(u^N_{j,l}x̃_t+w^N_{j,l}ẽ_t) for t in (nx_l,nx_{l+1}], and dQ_N/dP_0=Z_N=prod_t(1+g_t). Since |g_t|<=C a*_N(1+sqrt(k_N))->0 uniformly, 1+g_t>=1/2 eventually. As g_t is odd in S_t given R_t, E_0[g_t | past]=0, so Q_N is a probability law. It is null, for the following reasons.

* Oddness gives E_{Q_N}[x̂_t^2 | past]=E_0[x̂_t^2(1+g_t) | past]=1, so E_{Q_N}X_t^2=v_N.
* E_0[x̂_tx̃_t]=s_N<=1 and E_0[x̂_tẽ_t]=(rho_N-(rho_N/s_N)s_N)/sigma_N=0. Hence |E_{Q_N}[x̂_t | past]|<=sum_j|a_{j,t}||u_{j,l}^N|. If lambda<infinity and |T_t|=j this is at most (j/sqrt(h))(zeta/j)=kappa when 0<lambda<infinity, and at most h^{-1/2}zeta=kappa when lambda=0 (j=1). If lambda=infinity then u=0 and it is 0.

So E_0[phi_NZ_N]<=alpha. Now expand log Z_N. The cubic terms are at most C max|g_t| sum g_t^2->0. Replacing x̃,ẽ by x̂,ê in sum g_t costs an error whose variance tends to zero, so

    sum g_t = sum_{j,l}[u^N_{j,l}(B^N_j(x_{l+1})-B^N_j(x_l))+w^N_{j,l}(C^N_j(x_{l+1})-C^N_j(x_l))]+o_P(1).

By Lemma 6, sum g_t^2 may be replaced by sum_t E_0[g_t^2 | past], which by (3.1) equals sum_{j,l}((u^N_{j,l})^2+(w^N_{j,l})^2)(A_j(x_{l+1})-A_j(x_l))+o_P(1). (Lemma 6 is applied separately to x̃^2, ẽ^2 and x̃ẽ, with weights a_{j,t}^2 times bounded past-measurable factors split by sign.) By continuous mapping, along a further subsequence that includes the finitely many extra time points, Z_N converges in law to Z(u,w) jointly with phi_N and the processes. The limit law of phi and the rational coordinates is unchanged, and the extra coordinates agree with the continuous paths. Both Z_N and Z(u,w) have mean one, the latter because its coefficients are bounded, so Z_N is uniformly integrable. Hence E_G[fZ(u,w)]=E[phi Z(u,w)]=lim E_0[phi_NZ_N]<=alpha. Therefore the limit curve lies in A^G_{lambda,rho}. QED

---

## 5. Duality in the Gaussian model

Let (𝓕_x) be the completed filtration of all B_j,C_j. For a simple field b (finitely many channels, B-coefficients only) put

    Gamma_x(b)=sum_j∫_0^x b_jdB_j-sum_j c_j∫_0^x|b_j|dA_j,  Gamma(b)=Gamma_1(b).

**Proposition 9.** Let f_0 be measurable, 0<=f_0<=1, with E_G[f_0Z(u,w)]<=alpha for all admissible simple u,w. Then there are simple b_k and Y_k in L^2(G) with Y_k<=alpha+Gamma(b_k) and Y_k->f_0 in L^2(G).

*Proof.* Let 𝒞={Y in L^2: Y<=alpha+Gamma(b) for some simple b}. It is convex, since b->Gamma(b) is concave and simple fields are closed under convex combinations. Suppose f_0 is not in its closure. Then some g in L^2 satisfies E[f_0g]>s:=sup_{Y in 𝒞}E[Yg]. As 𝒞-L^2_+ is contained in 𝒞, g>=0. Taking Y=alpha+qGamma(b) with q->infinity gives E[gGamma(b)]<=0 for every simple b, and taking b=0 gives s>=alpha E g. So E g>0, and we may normalise E g=1; then E[f_0g]>alpha. Since E Gamma(b)<=0, replacing g by (1-delta)g+delta with small delta>0 keeps both properties. So assume g>=delta.

*Representation.* By martingale representation for the independent processes B_j,C_j, M_x=E[g | 𝓕_x]=1+sum_j∫eta_jdB_j+sum_j∫gamma_jdC_j with predictable eta,gamma and E sum_j∫(eta_j^2+gamma_j^2)dA_j<infinity. As M>=delta, put u_j=eta_j/M and w_j=gamma_j/M, so g=Z(u,w). For simple b, 0>=E[gGamma(b)]=E sum_j∫(b_jeta_j-c_j|b_j|M)dA_j. Clipped simple fields are dense, in L^2(dG dA_j), in the bounded predictable fields on finitely many channels: the predictable sigma-field is generated by sets (x,x']×F with F in 𝓕_x, and 1_F is an L^2-limit of bounded continuous functions of finitely many process values up to x. So the inequality extends to all such b. Choosing b_j=sign(eta_j)1{|eta_j|>c_jM} for one j at a time gives |u_j|<=c_j almost everywhere.

*Approximation.* Let S_k be the first time sum_j∫(u_j^2+w_j^2)dA_j reaches k. Put u^k_j=u_j1{x<=S_k, j<=k} and w^k_j=w_j1{x<=S_k, j<=k, |w_j|<=k}. The total quadratic variation is almost surely finite, so sum_j∫((u_j-u_j^k)^2+(w_j-w_j^k)^2)dA_j->0 almost surely and Z(u^k,w^k)->Z(u,w) in probability. All these variables have mean one: Novikov's condition applies to Z(u^k,w^k), and E g=1. By Scheffé's lemma the convergence is in L^1. For fixed k, approximate (u^k,w^k) in L^2(dG dA) by simple fields, clipped to |u_j|<=c_j and |w_j|<=k. Again the exponentials converge in probability with means one, hence in L^1. The hypothesis on f_0 therefore gives E[f_0g]<=alpha, a contradiction. QED

---

## 6. Inner inclusion

**Proposition 10.** Let f_0 satisfy the constraints defining A^G_{lambda,rho}, and let T,eta>0. There are level-alpha tests phi_N with limsup_N sup_{tau<=T}|E_{P_tau}phi_N-E_G[f_0L_tau]|<=eta.

*Proof.* Let delta,e in (0,1) be small. By Proposition 9 choose a simple b and Y in L^2 with Y<=alpha+Gamma(b), E|Y-f_0|<=e and E Y^-<=delta e; the last is possible because f_0>=0. Let 𝒱_x=alpha+Gamma_x(b), a supermartingale under G. Then 𝒱_x>=-E[Y^- | 𝓕_x], so by Doob's inequality P_G(inf_x𝒱_x<=-delta)<=E Y^-/delta<=e. Choose also a bounded continuous function G_0 of finitely many process values, 0<=G_0<=1, with E_G|G_0-f_0|<=e.

*Capital on the record.* Let b^N_{j,l} be the coefficients of b evaluated at B^N,C^N, and beta_t=sum_jb^N_{j,l}a_{j,t} for t in (nx_l,nx_{l+1}]. Put

    𝒱^N_s=alpha+sum_{t<=s}[beta_tx̂_t-(kappa|beta_t|/2)(1+x̂_t^2)].

*Supermartingale under every null law Q.* The increments are integrable as beta_t is bounded and E_QX_t^2<infinity. With m_2=E_Q[x̂_t^2 | past], E_Q[beta_tx̂_t | past]<=|beta_t|kappa sqrt(m_2)<=(kappa|beta_t|/2)(1+m_2).

*The largest loss vanishes.* Every admissible magnitude is at most M_N, and |beta_t|<=Ca*_N. So on every record one step loses at most

    ell_N=C a*_N M_N/sqrt(v_N)+C kappa a*_N(1+M_N^2/v_N).

Note M_N^2>=v_N. If lambda<infinity, then a*_N=J/sqrt(h) and min(n,h)>=c_0h for some c_0>0, so M_N^2/(v_Nh)->0. The first term is a constant times (M_N^2/(v_Nh))^{1/2}, and the second is at most a constant times M_N^2/(v_Nh). If lambda=infinity, put q_N=M_N^2/(v_Nn)->0. Then a*_N=2K_Nn^{-1/2} with K_N<=q_N^{-1/4}, so the first term is at most Cq_N^{1/4}. The second is at most C h^{-1/2}K_Nn^{-1/2}·q_Nn=C(n/h)^{1/2}K_Nq_N<=C q_N^{3/4}, because n<=h eventually. So ell_N->0; in particular ell_N<=delta eventually.

*The test.* Let s* be the first s with 𝒱^N_s<-delta (s*=infinity if there is none). Then 𝒱^N_{n∧s*}>=-delta-ell_N>=-2delta on every record. Define

    𝒲_N=alpha(𝒱^N_{n∧s*}+2delta)/(alpha+2delta)>=0,   phi_N=min(1,𝒲_N,G_0(B^N,C^N)).

Under every null law Q, E_Qphi_N<=E_Q𝒲_N<=alpha by optional stopping. So phi_N is a level-alpha test.

*Limit under P_0.* For 0<lambda<infinity, or lambda=0 with j=1, kappa|a_{j,t}|=(zeta/j)a_{j,t}^2=c_ja_{j,t}^2. By (3.1) and Lemma 6 applied to x̂_t^2-1 (with q_t=kappa|beta_t|<=Ca_{j,t}^2 summed over the channels of b), sum_{t<=nx}(kappa|beta_t|/2)(1+x̂_t^2) has the same limit as sum_{t<=nx}kappa|beta_t|, namely sum_jc_j∫_0^x|b_j|dA_j, uniformly in x by monotonicity. If lambda=infinity, then E_0 sum kappa|beta_t|<=C h^{-1}E_0 sum|T_t|<=C h^{-1}(n E_0 sum T_t^2)^{1/2}<=C(n/h)^{1/2}->0, and since E_0x̂_t^2=1 the compensator tends to 0 in L^1, in agreement with c_1=0. With Lemma 7 and continuous mapping, x->𝒱^N_{floor(nx)} converges in law in D[0,1] to 𝒱, jointly with (B^N,C^N) and L_{N,tau_N}. In particular limsup P_0(s*<=n)<=P_G(inf_x𝒱_x<=-delta)<=e.

*Error.* Let psi=min(1,max(0,alpha(𝒱_1+2delta)/(alpha+2delta)),G_0). Off {s*<=n}, phi_N is the same functional of (𝒱^N_n,B^N,C^N) as psi is of (𝒱_1,B,C). First, (psi-f_0)^+<=|G_0-f_0|. Second, 𝒱_1>=Y>=f_0-|Y-f_0|, and since f_0<=1,

    alpha(𝒱_1+2delta)/(alpha+2delta)>=alpha𝒱_1/(alpha+2delta)>=f_0-|Y-f_0|-2delta/alpha

when 𝒱_1>=0; when 𝒱_1<0 we have f_0<=|Y-f_0|, and the right side is negative. So E_G|psi-f_0|<=2e+2delta/alpha. Let tau_N->tau<=T. By uniform integrability of L_{N,tau_N} and passage to subsequences for the indicators 1{s*<=n}, converging in law to some I with E I<=e,

    limsup|E_0[phi_NL_{N,tau_N}]-E_G[f_0L_tau]| <= E[(|psi-f_0|+I)L_tau] <= 2(3e+2delta/alpha)^{1/2}exp(T^2/2),

by Cauchy-Schwarz, using that |psi-f_0|+I is between 0 and 2 and E L_tau^2=exp(tau^2). Choose e,delta so that the right side is at most eta. As tau_N was arbitrary, the bound holds for the supremum over tau<=T. QED

---

## 7. Hausdorff convergence and the envelope: part (C)

**Compactness.** A^G_{lambda,rho} is compact for d. Given f_k satisfying the constraints, a subsequence converges weak-* in L^infinity(G) to some f (L^1(G) is separable). The bounds 0<=f<=1 and E[fZ(u,w)]<=alpha persist, and E[f_kL_tau]->E[fL_tau] for each tau. The curves are equicontinuous on compact sets because tau->L_tau is continuous in L^1, so the convergence is locally uniform.

**Hausdorff convergence.** If sup_{p in A_N}d(p,A^G) did not tend to 0, some power curves p_N in A_N would stay at distance >=eps from A^G along a subsequence, contradicting Proposition 8. If sup_{q in A^G}d(q,A_N) did not tend to 0, there would be q_N in A^G with d(q_N,A_N)>=eps along a subsequence. By compactness q_N->q in A^G along a further subsequence, so d(q,A_N)>=eps/2 eventually. This contradicts Proposition 10 with T so large that 2^{-T}<eps/8 and eta<=eps/8. Taking closures of the sets does not change these distances. So A_N->A^G_{lambda,rho}.

**Envelope.** For fixed tau, p->p(tau) is uniformly continuous for d. So beta_N(tau)=sup_{p in A_N}p(tau)->sup_{f}E_G[fL_tau], the supremum being over f satisfying the constraints. Put e_j=(rho tau-c_j)_+ and let s>=0 satisfy s^2=sum_je_j^2A_j(1), which is at most rho^2tau^2.

*Upper bound.* Let u*_j=min(rho tau,c_j), w*_j=sigma tau. The constant fields equal to these for j<=J and 0 for j>J are simple and admissible, and their exponentials converge in L^1 to Z*=Z(u*,w*), since sum_jA_j(1)=1. So E_G[fZ*]<=alpha. As L_tau=Z(rho tau,sigma tau), L_tau/Z*=exp(sum_je_jB_j(1)-(1/2)sum_j(rho^2tau^2-u*_j^2)A_j(1)). Under Z*G the variable S=sum_je_jB_j(1) is normal with variance s^2, and under L_tauG its mean is larger by sum_je_j(rho tau-u*_j)A_j(1)=s^2. By the Neyman-Pearson lemma E_G[fL_tau]<=Phi(Phi^{-1}(alpha)+s). If s=0 then L_tau=Z* and the bound is alpha.

*Attainment.* If s=0 use f=alpha. If s>0 let f=1{S>sum_je_jc_jA_j(1)+s Phi^{-1}(1-alpha)}. Under Z(u,w)G with |u_j|<=c_j, Girsanov's theorem gives S=sum_je_jB̃_j(1)+sum_je_j∫u_jdA_j<=sum_je_jB̃_j(1)+sum_je_jc_jA_j(1), where sum_je_jB̃_j(1)~N(0,s^2). So E_G[fZ(u,w)]<=alpha and f is admissible. Under L_tauG the drift of B_j is rho tau A_j, and sum_je_j(rho tau-c_j)A_j(1)=s^2, so E_G[fL_tau]=Phi(Phi^{-1}(alpha)+s).

*Value of s.* For lambda=0, A_1(1)=1 and c_1=zeta give s=(rho tau-zeta)_+. For lambda=infinity, c_1=0 gives s=rho tau. For 0<lambda<infinity,

    s^2=sum_{j>=1}(rho tau-zeta/j)_+^2(2j^2/lambda)∫_0^1P(|U_{lambda x}|=j)dx=(2/lambda)∫_0^1E[(rho tau|U_{lambda x}|-zeta)_+^2]dx.

Since s>=0, this identifies s=s_lambda(tau) as the nonnegative square root, and part (C) is proved. QED

---

## Remarks on three points

1. *Quadratic loss kappa|b_t|M_N^2/(2v_N).* It is bounded in Section 6 by CM_N^2/(v_Nh) for lambda<infinity and by C q_N^{3/4}, q_N=M_N^2/(v_Nn), for lambda=infinity. Both vanish under M_N^2=o(v_N min(n,h)).
2. *Weak law for sum kappa|b_t|(x̂_t^2-1).* Lemma 6 proves it from uniform integrability of x̂_t^2 alone; no fourth moment of R is used.
3. *Dense regime n<<h.* The truncation |T_t|<=K_N sqrt(n/D) makes the bet at most 2CK_N n^{-1/2}. The discarded clock is controlled by Lemma 4 through a lower bound for the truncated clock and convergence of E sum T_t^2, so no bound on E sum T_t^4 is needed.

## Finite checks (separate from the proof)

`verify.py` runs these finite illustrations: certifying the LP optima for part (A) with exact rational primal and dual bounds, testing Lemma 1 cluster bounds, Lemma 2 first moments and vanishing cross terms via exact path enumeration, Lemma 3 joint coincidence probabilities, Gaussian clock identities, one-step algebra for part (C), and the finite-design simulation. Running `verify.py` prints the checks, and with the option `--write` it also writes `results.json` beside the script. Neither output is in this folder.

* **(1) Linear program** (m=1, n=3, theta=1/2, alpha=1/10). `verify.py` solves the dual-simplex LP at tight tolerances and certifies each optimum in exact rational arithmetic via a feasible primal test (lower bound) and an exact martingale law (upper bound) that agree to all six displayed decimals; for r=64 these bounds bracket the optimum in (0.100892944, 0.100892945), rounding to 0.100893. The bound in (A), the crash law's conditional means and its total variation distance are exact rationals. Every conditional mean is exactly 0.

| r | LP optimum | bound in (A) | TV distance | E min(1,sum p_t) |
|---|---|---|---|---|
| 4 | 0.118842 | 0.229431 | 0.124953 | 0.129431 |
| 16 | 0.103755 | 0.134274 | 0.034011 | 0.034274 |
| 64 | 0.100893 | 0.108729 | 0.008712 | 0.008729 |
| 256 | 0.100221 | 0.102193 | 0.002192 | 0.002193 |

* **(2) Simulation** (400 paths per arm, seeded, alpha=0.1, rho tau=2zeta, largest design m=12). The bet is the delta hedge of the Gaussian indicator in realised-information time, turned off (set to zero, with the tracked score and remaining variance frozen) whenever remaining variance is at most 0.02 s^2, and reduced whenever its worst-case loss would exceed current capital. Because both adjustments are predictable, the simulated test is a level-alpha test by the supermartingale argument of Section 6.

| n/D | r | mean sum p_t | mean largest proposed loss | power (s.e.) | Gaussian value |
|---|---|---|---|---|---|
| 1/16 | 3 | 8.08 | 0.75 | 0.285 (0.011) | 0.399 |
| 1/16 | 3 | 8.04 | 0.71 | 0.297 (0.011) | 0.399 |
| 1/16 | 8 | 3.69 | 2.70 | 0.133 (0.002) | 0.399 |
| 1 | 7 | 16.20 | 0.36 | 0.420 (0.022) | 0.496 |
| 1 | 45 | 2.49 | 3.06 | 0.218 (0.009) | 0.496 |
| 1 | 2048 | 0.055 | 1644 | 0.100 (0.000) | 0.496 |
| 16 | 16 | 37.47 | 0.20 | 0.622 (0.023) | 0.680 |
| 16 | 256 | 2.32 | 3.59 | 0.324 (0.012) | 0.680 |
| 16 | 65536 | 0.0091 | 24032 | 0.100 (0.000) | 0.680 |

At the largest scale the power is alpha to three decimals for n/D=1 and n/D=16, and 0.133 for n/D=1/16. At the smallest scale it is still below the Gaussian value at these sizes. At n/D=1 it rises with m (0.328, 0.377, 0.420 for m=8, 10, 12); at n/D=16 it is flat within error (0.619, 0.624, 0.622). So the simulation shows the predicted transition but not that the Gaussian value is reached. That statement rests on the proof. For n/D=1/16 with m=8 and 10 the constraint tau<=sqrt(h) rules out zeta=1, so zeta=0.3 is used there. Magnitudes below 3 are rounded up to 3 to keep three support points, so in the sparse cells the first two scales coincide, and for m=8 and 10 all three do.
