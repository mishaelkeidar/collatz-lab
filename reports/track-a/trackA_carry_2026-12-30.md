# Track A — Binary carry constraints in $3x+1=x+2x+1$ (30 Dec 2026)

Exploratory session for מישאל. No proof of Collatz, no novelty claim:
everything below is elementary, and the popcount/carry identity was
already in the journal. Script: `experiments/track-a/trackA_carry_2026-12-30.py`
(exact integer arithmetic; all checks pass, odd $x<200{,}000$ plus
exhaustive finite enumerations stated below). `proof_notes.md` not edited.

**Headline.** The carry sequence has an exact, simple characterisation
(all runs have length $\ge2$), and it is *strictly coarser* than the
residue/exponent information already in the journal: a length-$N$ carry
prefix has only $\mathrm{Fib}(N)$ possibilities versus $2^{N-1}$ odd
residues mod $2^N$, the full carry sequence does not determine the
exponent $a=v_2(3x+1)$ (counterexample $x=5$ vs $x=7$), and adjoining
carry variables to the cycle equations is a definitional extension that
cannot change satisfiability. Carry constraints over a cycle are
therefore reformulations, not independent constraints. The one carry
statistic not covered by the journal's linear bit-metric impossibility
is $C(x)=\sum_i c_i$ itself as a potential feature; that is the only
suggested follow-up.

## 1. Exact formulation

Domain: $x$ odd positive (2-adic odd integers in §2.3). Bits
$b_i\in\{0,1\}$, $b_0=1$, $b_i=0$ for large $i$. Simultaneous addition
$x+2x+\varepsilon$, $\varepsilon=+1$ (Collatz) or $\varepsilon=-1$
(control):

$$c_0=0,\qquad t_i=b_i+b_{i-1}+\varepsilon\mathbf 1_{i=0}+c_i
\quad(b_{-1}:=0),$$
$$d_i=t_i\bmod 2,\qquad c_{i+1}=(t_i-d_i)/2.$$

$d_i$ are the bits of $3x+\varepsilon$; $c_i$ is the carry *into*
column $i$. For $\varepsilon=+1$: $t_0=2$, so $d_0=0$, $c_1=1$, and
$t_1=b_1+2$, so $d_1=b_1$, $c_2=1$ regardless of $b_1$.
For $\varepsilon=-1$: $t_0=0$, $c_1=0$, and $c_i\in\{0,1\}$ for $i\ge1$.
For $i\ge1$ both signs obey the same recurrence

$$c_{i+1}=\mathrm{majority}(b_i,b_{i-1},c_i),\qquad
d_i=b_i\oplus b_{i-1}\oplus c_i. \tag{1}$$

Write $C(x)=\sum_{i\ge1}c_i$, $s(x)=$ popcount, $a=v_2(3x+\varepsilon)$,
$T_\varepsilon x=(3x+\varepsilon)/2^a$.

**Domain warning (adversarial).** "The carry sequence" is not intrinsic
to $3x+1$; it depends on the decomposition/order. For $x=7$ simultaneous
$x+2x+1$ gives $c=11110\ldots$, while sequential $(x+2x)+1$ gives
first-stage carries $01110\ldots$. Every statement below is for the
simultaneous definition above.

**Threshold form.** For $i\ge1$, with $X_i=x\bmod 2^i$,

$$c_i=\Big\lfloor\frac{3X_i+\varepsilon}{2^i}\Big\rfloor-b_{i-1}, \tag{2}$$

since the column sums below $i$ total
$X_i+2X_{i-1}+\varepsilon=D_i+c_i2^i$ ($D_i=(3x+\varepsilon)\bmod2^i$)
and $3X_i+\varepsilon$ exceeds this by exactly $b_{i-1}2^i$.
So $c_i$ is a function of $x\bmod 2^i$; a prefix $c_1\ldots c_N$ is a
function of $x\bmod 2^N$, i.e. any condition on it is a union of
residue classes mod $2^N$.

## 2. Which carry sequences are realisable

### 2.1 Theorem (plus sign)

For odd positive $x$, $c_1=c_2=1$, $c_i=0$ eventually, and **every run
of $c_1c_2\ldots$ has length $\ge2$** (equivalently no $010$ and no
$101$ occur). Conversely every such sequence is $c(x)$ for some odd
positive $x$.

*Proof.* Necessity: if $c_{i+1}\ne c_i$ ($i\ge1$), then by (1)
$b_{i-1}\ne c_i$ (else majority $=c_i$) and then
$c_{i+1}=b_i$. Hence $b_i=c_{i+1}$, so
$c_{i+2}=\mathrm{majority}(b_{i+1},b_i,c_{i+1})=c_{i+1}$: a flip is
always followed by a repeat, i.e. no isolated runs. With $c_1=c_2=1$
the first run also has length $\ge2$.

Sufficiency: construct bits run by run. Invariant: at the start index
$i$ of a run of value $v$, $b_{i-1}=c_i=v$ (true at $i=1$ since
$b_0=c_1=1$). For a run of length $L\ge2$ set $b_j=v$ for
$j\le i+L-3$, and $b_{i+L-2}=b_{i+L-1}=1-v$. Direct check with (1):
$c$ stays $v$ through the run, flips to $1-v$ at $i+L$, and the
invariant holds for the next run. After the last (1-)run, set all
further $b_j=0$; then $c$ is $0$ forever and $x$ is finite odd. ∎

The script verifies the construction on all $273$ run patterns with
$1,3,5$ finite runs of lengths $2$–$4$.

### 2.2 Control (minus sign)

For $3x-1$: $c_1=0$, no $010$/$101$ (same flip argument), $c_i=0$
eventually; the *initial* 0-run may have length $1$ (e.g. $x=7$:
$c=01110\ldots$), all later runs have length $\ge2$. Conversely every
such sequence occurs: $b_1=c_2$ is forced, at $i=2$ the invariant
$b_1=c_2$ holds, and the run construction of §2.1 applies from there.

### 2.3 2-adic version

For odd 2-adic $x$ the same proof gives: $c_1=c_2=1$, all runs
$\ge2$, final run possibly infinite (either value) or infinitely many
runs; all such sequences occur (in a final infinite run of value $v$,
set $b_j=v$ throughout). E.g. $x=-1$ (all bits $1$) has $c_i=1$ for
all $i\ge1$.

### 2.4 Fibres are infinite; high bits are invisible

If $K$ is large enough that $b_{K-1}=b_K=b_{K+1}=0$ and
$c_K=c_{K+1}=0$, then $x+2^K$ has the *same* carry sequence and the
same $a$ as $x$ (the isolated bit creates no carry ones). Hence every
fibre is infinite, and $c(x)$ determines neither $|x|$, nor $s(x)$,
nor $Tx$: e.g. $x=1$ and $x=9$ have identical $c=1100\ldots$ and
$a=2$, but $Tx=1$ vs $7$ with different successor carries.

## 3. Carry prefix counting: exponentially coarser than residues

**Proposition.** The number of possible prefixes $c_1\ldots c_N$
($N\ge2$) is exactly $\mathrm{Fib}(N)$ (standard Fibonacci,
$\mathrm{Fib}(2)=1,\mathrm{Fib}(3)=2$), versus $2^{N-1}$ odd residues
mod $2^N$.

*Proof.* Let $f_N$ be the count and $g_N$ the number of prefixes
ending in a flip pair ($01$ or $10$). A prefix ending in an equal pair
extends in $2$ ways, one ending in a flip pair in $1$ way (the next
bit is forced, §2.1), so $f_{N+1}=2f_N-g_N$; extensions that flip come
only from equal-ending prefixes, so $g_{N+1}=f_N-g_N$. Eliminating
$g$ gives $f_{N+2}=f_{N+1}+f_N$, with $f_2=1$, $f_3=2$. ∎

Verified exhaustively for $N=2\ldots16$ ($1,2,3,5,\ldots,987$).
So a carry prefix carries $\sim N\log_2\varphi\approx0.694N$ bits
against $N-1$ bits for the residue; on average $\ge2^{N-1}/\mathrm{Fib}(N)
\asymp(2/\varphi)^N$ odd residues share each carry prefix.

**Incomparability with the exponent.** Neither of $c(x)$, $a$ determines
the other:

| claim | counterexample |
|---|---|
| $c$ determines $a$ | $x=5$: $c=11110\ldots$, $a=4$, $Tx=1$; $x=7$: same $c$, $a=1$, $Tx=11$ |
| $a$ determines $c$ | $x=3$: $a=1$, $c=1110\ldots$; $x=11$: $a=1$, $c=111110\ldots$ |
| $c$ and $a$ determine $Tx$ or $c(Tx)$ | $x=1$ vs $x=9$ (§2.4) |
| first carry-run length $L_1=a$ | $x=7$: $L_1=4$, $a=1$; $x=3$: $L_1=3$, $a=1$ |

## 4. Exact relations that do hold

### 4.1 First run vs exponent

**Proposition.** Let $L_1$ be the length of the first carry run.
If $a$ is even, $L_1=a$. If $a$ is odd, $L_1\ge a+2$. In particular
$L_1\ge a$, $L_1\ne a+1$, and $c_3=0\iff a=2$.

*Proof.* For $i<a$, $d_i=0$. Induction from $c_1=1$, $b_0=1$ using (1):
$b_i$ alternates ($b_i=1$ iff $i$ even) for $i<a$ and $c_i=1$ for
$1\le i\le a$. At $i=a$, $d_a=1$ forces $b_a=b_{a-1}$, which is $1$ if
$a$ is odd and $0$ if $a$ is even; then
$c_{a+1}=\mathrm{majority}(b_a,b_{a-1},1)=b_a$. If $a$ even,
$c_{a+1}=0$ and $L_1=a$. If $a$ odd, $c_{a+1}=1$ and
$c_{a+2}=\mathrm{majority}(b_{a+1},1,1)=1$, so $L_1\ge a+2$. ∎

This is a translation of the known low-bit pattern, not new
information: $L_1$ even does not imply $a=L_1$ ($x=7$).

### 4.2 Popcount identity, bounds, moment identity

Summing the column equations $t_i=d_i+2c_{i+1}$ over $i$ (finite sums,
$c_0=0$, $c_i=0$ eventually):

$$s(T_\varepsilon x)=2s(x)+\varepsilon-C(x). \tag{3}$$

(Already in the journal for $\varepsilon=+1$.) Hence for $\varepsilon=+1$:
$2\le C(x)\le2s(x)$ and $C(x)\le L+1$ ($L=$ bit length), all sharp:
$C=2$ for $x=2^k+1$, $k\ge3$; $C=2s$ for alternating
$x=5,21,85,\ldots$ ($Tx=1$); $C=L+1$ for Mersenne $x=2^L-1$.
Both naive strengthenings fail: $C\ge s+1$ fails at $x=9$
($C=2$, $s=2$); $C\le s+1$ fails at $x=5$ ($C=4$, $s=2$).

Weighting columns by $i$ gives the first-moment identity
$M(3x+1)=2M(x)+s(x)-P+2C(x)$ where $M=\sum i b_i$, $P=\sum i c_i$
(verified in script). It is the derivative of the same definitional
system; over a cycle it becomes a relation among bit moments, $a_j$,
$s_j$ and $P_j$ — again a transform of bit data, not an extra equation.

### 4.3 Cycle sums

Over a cycle $x_0\to\cdots\to x_{m-1}\to x_0$ of $T_\varepsilon$,
summing (3) telescopes:

$$\sum_j C(x_j)=\sum_j s(x_j)+\varepsilon m. \tag{4}$$

For $\varepsilon=+1$, $C(x_j)\ge L_1^{(j)}\ge a_j$ (§4.1) gives
$A=\sum a_j\le\sum s(x_j)+m$ — far weaker than known cycle bounds
(it only forces average $s(x_j)\ge A/m-1$, and since
$s(x)\le\log_2x+1$ this gives average $\log_2x_j\ge A/m-2$, trivial).
Control: (4) holds for the $3n-1$ cycles $[1]$, $[5,7]$,
$[17,25,37,55,41,61,91]$ with $\varepsilon=-1$ (script), while
$C\ge a$ *fails* for $3n-1$ ($x=1,5$: $a=1$, $C=0$). So the shared
carry constraints (no isolated runs, (3), (4)) are satisfied by
genuine $3n-1$ cycles and cannot by themselves exclude $3n+1$ cycles;
the sign enters only through $c_1$ and the $\pm m$ in (4).

### 4.4 Successor linking constraints exist but are residue conditions

$c(Tx)$ is not independent of $c(x)$ at equal prefix length: exhaustive
enumeration over $b_0\ldots b_9$ (which determine both length-8
prefixes when $c_1\ldots c_4=1100$, forcing $a=2$) shows
$c$-prefix $11000000$ allows only $16$ of the $21$ length-8 successor
prefixes, forbidding exactly those with first run exactly $3$
($11100000,11100001,11100011,11100110,11100111$). But this is a
condition on $x\bmod 1024$ — a union of residue classes, per (2) —
not a new dynamical law. At mismatched scale it vanishes:
$c$-prefix $1100$ allows **all $21$** length-8 successor prefixes
(free high bits of $x$ encode $Tx$), also verified exhaustively.

## 5. Does carry structure add anything beyond residue/exponent?

**No, in the logical/information sense; possibly yes as bookkeeping.**
Three precise statements:

1. **Definitional extension.** Carry variables are defined from the
   bits of $x_j$ by (1). Adjoining them (and any consequence such as
   (3), (4), run constraints) to the cycle system
   $x_{j+1}=(3x_j+1)/2^{a_j}$, $x_m=x_0$ does not change the projection
   onto $(x_j)$: satisfiability is unchanged. Any "carry constraint
   over a cycle" is equivalent to some condition on the $x_j$, hence
   (via $x=C/(2^A-3^m)$) on the exponent sequence plus integrality.
   Auxiliary variables can shorten proofs — (3) is an example — but
   they cannot supply an independent obstruction.

2. **Finite-step constraints cannot exclude exponent sequences.**
   By the journal's prior result every exponent sequence
   $(a_0,\ldots,a_{m-1})$ is realised by an odd positive $x$ (unique
   residue mod $2^{A+1}$); its iterates automatically satisfy every
   universal single-step carry constraint. So no argument using only
   the exponent sequence plus per-step carry legality can exclude a
   cycle pattern; the closing condition $T^mx=x$ must be used, and
   then one is back to the cycle equation. (Script illustrates:
   all $64$ length-3 sequences with $a_i\in1..4$, unique residue,
   carries legal.)

3. **Composition destroys the 1-bit state.** One step has a 1-bit
   carry, but $T^m x=(3^mx+B)/2^A$ computed in binary has
   multiplication carries $k_{i+1}=\lfloor(3^mb_i+k_i+B_i)/2\rfloor$
   with $k_i\le3^m$: the composite carry state grows exponentially
   in $m$, i.e. it re-encodes exactly the residue information.
   There is no uniform finite-state carry constraint over long
   segments beyond what residues already give.

**Carry potential test (failed).** $\phi(x)=\log_2x+wC(x)$ cannot
strictly decrease at every step for any real $w$: $x=3\to5$ has
$C:3\to4$ and $Tx>x$, forcing $w<-\log_2(5/3)<0$; $x=11\to17$ has
$C:5\to2$ and $Tx>x$, forcing $w>\log_2(17/11)/3>0$. Even simpler,
$x=51\to77$ has $Tx>x$ with $C$ unchanged. (One-step descent is of
course already impossible for $\log_2x$ alone; the point is $C$ does
not repair it. $K$-step potentials with a $C$ term are *not* ruled
out here.)

## 6. What was tested / proved / failed

**Proved** (elementary, full proofs above): automaton form (1);
threshold form (2); exact realisability characterisation for both
signs, finite and 2-adic (§2); infinite fibres (§2.4);
$\mathrm{Fib}(N)$ prefix count (§3); first-run/exponent relation
(§4.1); popcount and moment identities, sharp bounds (§4.2);
cycle sum (4) and $A\le\sum s+m$ (§4.3); no-new-information
statements (§5.1–5.3).

**Checked computationally** (exact arithmetic, script passes):
all identities/characterisations for odd $x<200{,}000$, both signs;
construction from $273$ prescribed run patterns; prefix counts
$N=2\ldots16$; successor-prefix enumerations (§4.4); cycle sums on
plus $[1]$ and three minus cycles; exponent-sequence illustration.

**Failed / broken candidates:** $c$ determines $a$ ($5$ vs $7$);
$a$ determines $c$ ($3$ vs $11$); $c+a$ determines $Tx$ ($1$ vs $9$);
$L_1=a$ and $L_1\equiv a\pmod2$ ($x=7$); $C\ge s+1$ ($x=9$);
$C\le s+1$ ($x=5$); $C\ge a$ for $3n-1$ ($x=1,5$); unrestricted
successor prefix at equal length ($11000000\not\to11100000$);
restricted successor prefix at mismatched length ($1100$ allows all);
$\log_2x+wC(x)$ one-step descent (any $w$); carry sequence as an
intrinsic invariant (order-dependence, $x=7$).

## 7. Next step

Do not search for an independent carry obstruction — §5 shows there
is none beyond residue/exponent/closing-equation information. The
only carry statistic not already covered by the journal's linear
bit-metric Farkas impossibility (features $L,s,\mathrm{tr},R_1,R_0$,
trail, lead) is $C(x)$ (and similarly the number of carry runs).
Concrete follow-up: compute $C$ asymptotics on the existing Farkas
families (alternating: $C=2s$; sparse $2^k+1$: $C=2$; Mersenne:
$C=L+1$) and test whether adding a $wC$ term to $K$-step potentials
is also impossible, or whether it survives where bit metrics died.
Alternatively formalise §2.1 in Lean (small finite-automaton
statement) if a carry lemma is ever needed as a building block.
