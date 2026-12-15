# An arithmetic obstruction to a finite payoff test for fictitious play

**Theorem.** There is an affine family of two-player games $G_\alpha$ with four actions per player such that for every $0<\alpha<1$,

$$
\text{Fictitious play converges universally in }G_\alpha
\quad\Longleftrightarrow\quad
\alpha\text{ is irrational}.
$$

Universal convergence means that **every** initial mixed profile of weight one and **every** legal sequence of simultaneous pure best responses lead to profiles whose Euclidean distance from the Nash set tends to zero. The nearby equilibrium can change over time.

This refutes the third statement in [Formal Conjectures PR #10555](https://github.com/google-deepmind/formal-conjectures/pull/10555). On an affine line each polynomial in the payoffs is either identically zero or has finitely many roots. Any finite list of polynomial sign tests therefore gives a constant answer on some open subinterval of $(0,1)$. Every such interval contains both rational and irrational parameters.

The [Lean proof](Solution.lean) proves the stronger conclusion that the four-by-four convergence class is not $F_\sigma$. The proof below follows its construction. The [general classification problem](https://we-solve.github.io/problems/characterizing-universal-convergence-of-fictitious-play/) and the Borel question remain unsettled by this argument.

OpenAI Codex helped formalize the proof in Lean using Mathlib.

## The game

Row chooses $P,M,G_+,G_-$. Column chooses $(b,c)$ with $b\in \{0,1\}$ and $c\in \{+1,-1\}$. The following table gives the row payoff and two coefficients that determine the column payoff.

| Row action $a$ | Row payoff | $s(a)$ | $d(a)$ |
|---|---:|---:|---:|
| $P$ | $b-\alpha$ | $1$ | $0$ |
| $M$ | $\alpha -b$ | $-1$ | $0$ |
| $G_+$ | $0$ | $-1$ | $1$ |
| $G_-$ | $0$ | $-1$ | $-1$ |

Column receives $-b s(a)+c d(a)$. At time $t\ge 1$ let $x,y$ be the two empirical marginals, each initialized with weight one. Write

$$
v=t(\mathbb E_y b-\alpha),\qquad w=t\mathbb E_x s,\qquad D=t\mathbb E_x d.
$$

After multiplication by $t$, row's scores are $(v,-v,0,0)$ and column's score is $-bw+cD$. Row must choose $P$ if $v>0$ and $M$ if $v<0$. At $v=0$ all four choices tie. Column chooses $b=0$ for $w>0$ and $b=1$ for $w<0$. It chooses $c$ according to the sign of $D$. Either choice of the relevant coordinate is legal at zero. The simultaneous increments are

$$
(\Delta v,\Delta w,\Delta D)=(b-\alpha,s(a),d(a)).
$$

The two special rows have the same effect on $w$ as $M$. They can change $D$ only at an exact tie.

## Irrational parameters

Two hits of $v=0$ at times $t<t'$ imply $(t'-t)\alpha =\sum_{j=t+1}^{t'} b_j$, an integer. For irrational $\alpha$ the special rows can therefore be chosen at most once in total. Their empirical mass tends to zero, even if the initial profile places mass on them.

To control the other coordinates, put

$$
E(v,w)=|v|+h(w),\qquad h(w)=\max\{\alpha w,-(1-\alpha)w\}.
$$

For the move at time $t$, put $P_t=s(a_t)$ and $Q_t=\alpha-b_t$. These are slopes of maximizing linear pieces of the two terms, even at a tie. Thus $E_t=P_t v_t+Q_t w_t$, and the increments of $(v,w)$ are $(-Q_t,P_t)$. Using the slopes chosen at the next time as candidate slopes at the current time gives

$$
E_{t+1}\le E_t+Q_{t+1}P_t-P_{t+1}Q_t.
$$

Both slopes have magnitude at most one, so the energy can increase by at most two in a step. Fix a positive integer $L$. If $E_t>2L$, one of $|v_t|,|w_t|$ exceeds $L$. That coordinate retains its sign through the next $L$ steps, since neither coordinate moves by more than one per step. Consequently either $P$ or $Q$ is constant throughout the block. The cross terms in the displayed bound telescope, giving $E_{t+L}\le E_t+2$. If $E_t\le 2L$, the one-step bound gives $E_{t+L}\le 4L$.

For $k=t-1$, induction in blocks now gives $E_t\le E_1+4L+2k/L$. The initial partial block uses the one-step bound. Taking the upper limit of $E_t/t$ and then letting $L$ increase proves that $E_t/t\to0$.

It follows that $v/t,w/t\to0$ because $h(w)\ge \min(\alpha,1-\alpha)|w|$. Every cluster point has $\mathbb E_y b=\alpha$ and $\mathbb E_x s=\mathbb E_x d=0$. Both players are indifferent among all actions there. Thus every cluster point is Nash. Compactness of the profile space gives convergence in distance to the Nash set.

## Rational parameters

Write $\alpha=p/q$ with $p,r$ positive integers and $q=p+r$. Use $V=qv$ so that $\Delta V$ is $r$ for $b=1$ and $-p$ for $b=0$.

### A repeatable sequence of best responses

Start a period with $(V,w)=(pr,0)$. The following moves return to the same pair in $L=2q$ steps. The sign in the second line can be chosen separately each period.

| Steps | Row choices | $b$ | Ending $(V,w)$ |
|---:|---|---:|---|
| $r$ | $P$ throughout | $0$ | $(0,r)$ |
| $r$ | one $G_+$ or $G_-$, then $M$ | $0$ | $(-pr,0)$ |
| $p$ | $M$ throughout | $1$ | $(0,-p)$ |
| $p$ | $P$ throughout | $1$ | $(pr,0)$ |

The signs before each update give exactly the required best responses. Each period contributes $+1$ or $-1$ to $D$. We choose $c$ optimally at every step.

### Reaching the period from weight one

The state $(pr,0)$ can be too large for the initial profile. We give a finite construction of the prefix, keeping $D=0$ by using only $P,M$.

Every $(V,0)$ with $-p\le V\le r$ is available initially. Give $P,M$ equal weight and let $\Pr(b=1)=(V+p)/q$. To reach a larger positive integer $V>r$ with $w=0$, put $k=\lfloor V/r\rfloor$. A possible predecessor at $w=0$ is

$$
V'=V-2kr.
$$

Play $k$ copies of $M$ then $k$ of $P$, always with $b=1$. The first coordinate is negative before each $M$ and nonnegative before each $P$, while $w\le 0$ throughout. Thus these $2k$ moves are legal and end at $(V,0)$.

We have $-V\le V'<0$, with equality on the left only when $r$ divides $V$. In that case, if $V\ge q$, use $V'=q-V$ instead and choose $b=0$ on the first step only. This is legal at $w=0$ because $q-V\le 0$ allows $M$. The new first step ends at the same state as before and strictly reduces the predecessor magnitude.

For negative targets reverse both signs, exchange $p,r$, exchange $P,M$, and replace $b$ by $1-b$. The only way a backward step can preserve magnitude is therefore a sign flip at magnitude $A<q$ divisible by the applicable step size. For a positive target outside the initial interval, a flip requires $A\ge 2r$. For its negative counterpart a flip requires $A\ge 2p$. Both cannot occur at the same magnitude below $q$, since together they imply $A\ge p+r=q$. This proves reachability for both signs by strong induction on the magnitude, including the desired target $pr$. The argument works without requiring coprimality.

### A path that repeatedly stays far from all equilibria

At a return to $(V,w,D)=(pr,0,0)$, let $t_0$ be the current time and choose any integer $N>t_0$. Run four groups of $N$ periods. Choose the special rows in the order $+,-,-,+$ by group. Choose $c=+1$ throughout the first two groups and $c=-1$ throughout the last two. The successive values of $D$ at group ends are $N,0,-N,0$. Each choice is optimal given the sign before that move, including at ties.

At the end of the third group, the time is $t=t_0+3NL$, the cumulative score is $D=-N$ and at least $2NL$ units of column mass have been added to $c=+1$. Write $\delta=1/(1+3L)$. The empirical marginals then satisfy

$$
\mathbb E_x d=-N/t\le -\delta,\qquad
\Pr_y(c=+1)\ge 2NL/t\ge\delta.
$$

Any profile at Euclidean distance strictly less than $\delta/2$ has each individual probability within $\delta/2$ of its observed value. Both displayed statistics use just two probabilities. Such a nearby profile therefore has $\mathbb E_x d<0$ and $\Pr_y(c=+1)>0$. Column could improve by moving the positive mass on $c=+1$ to $c=-1$ while preserving $b$. Thus every Nash profile is at least $\delta/2$ away.

The fourth group restores $(V,w,D)=(pr,0,0)$, allowing the procedure to repeat with a new, larger $N$. The same positive lower bound holds at arbitrarily late times along a single legal path. In Lean, the lemma `excursions` constructs an infinite path from the finite segments. It tracks the earliest reachable time of a separated profile from which a return remains possible. If the path eventually avoided all separated profiles, that earliest time would be nonincreasing yet at least the current time, a contradiction.

## Why the convergence class is not Fσ

Every semialgebraic class in the PR is a finite union of intersections of closed polynomial zero sets and open positivity sets. In a metric space this gives an $F_\sigma$ set, a countable union of closed sets. Lean proves the equivalent claim that its complement is $G_\delta$.

Suppose the convergence class were $F_\sigma$. Pull back its complement along the continuous map $\alpha\mapsto G_\alpha$ and include the whole exterior of $(0,1)$. The result would be a dense $G_\delta$ subset of the real line, since it contains every rational. The irrationals are also dense $G_\delta$. By the Baire category theorem their intersection must meet $(0,1)$, contradicting the classification. This proves `not_fsigma` and hence `four_by_four_not_semialgebraic`. Specializing the universal claim to this size proves `refutation`.

The irrational parameters themselves form a Borel set. This obstruction alone cannot decide whether the convergence class is Borel in the full payoff space.


## Lean verification

The project uses Lean and Mathlib 4.35.0. To check the solution locally, run the
following in the repository root with Elan installed.

```sh
lake exe cache get
lake --wfail build Solution
```

[Challenge.lean](Challenge.lean) contains the public definitions and the three
statements checked by Palomar. [Solution.lean](Solution.lean) proves those statements.
[comparator.json](comparator.json) identifies the declarations and permits only
`propext`, `Classical.choice`, and `Quot.sound`. The Palomar workflow checks the exact
Git commit.
