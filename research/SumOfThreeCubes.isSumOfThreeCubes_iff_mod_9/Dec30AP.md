# How many rational noncubes can one prime detect?

**Weighted theorem.** Take a nonempty finite set of integers which
are noncubes in \(\mathbb Q\), with any positive real weights.
There are arbitrarily large primes \(p\equiv1\bmod3\) at which the
entire set consists of units and **strictly more than two thirds**
of the weight is on noncubes modulo \(p\). We can impose all the
[period and congruence conditions](Dec30MonitorBlock.lean) at any
fixed bound. See [AP.weighted](Dec30APWeighted.lean).

Consequently, given \(k\ge0\) and any such set of size
\(N<(3^{k+1}-1)/2\), the [universal sequence](Dec30Monitor.md)
can be chosen to detect every member in the first \(k\) primes.
Indeed one step leaves \(N'\) with \(3N'<N\) if \(N>0\),
so \(3(2N'+1)\le 2N+1\). The first prime can also be taken above
any prescribed threshold. [AP.prefix_test](Dec30APPrefix.lean)
includes the infinite continuation, hence retains the signed
interpolation and fixed row theorems.

## Simultaneous residue conditions

Let \(T\) be a finite list of nonzero signed integers. Write
\(\mathrm{Out}(T,m)\) if
\[
                 m\prod_{t\in T}t^{e_t}
\]
is a noncube in \(\mathbb Q\) for every choice of exponents
\(0,1,2\), one per occurrence. For \(p\equiv1\bmod L\), with
\(3\mid L,\ L>0\), let \(N_T(m)\) indicate that all of \(T\)
are cubes and \(m\) is a noncube modulo \(p\). This indicator is
zero off the progression. When \(\mathrm{Out}\) fails, the event
is [eventually empty](Dec30APOutside.lean).

For nonzero \(a,m\) we have the [identity](Dec30APIdentity.lean)
away from the primes dividing \(am\)
\[
       3N_{a::T}(m)=N_T(m)+N_T(ma)+N_T(ma^2)-2N_T(a).
\]
Indeed multiplication by a noncube cycles the three classes, giving
two noncubes among \(m,ma,ma^2\). Multiplication by a cube preserves
all three classes.

Start \(w([])=1\). Set \(w(a::T)=w(T)/3\) if
\(\mathrm{Out}(T,a)\), and \(w(a::T)=w(T)\) otherwise. By induction,
when \(\mathrm{Out}(T,m)\) holds the [prime series coefficient](Dec30APRate.lean)
of \(N_T(m)\) is exactly
\[
                     \frac{2 w(T)}{3\varphi(L)} .
\]
The base case is the [single noncube calculation](Dec30CubeDetect.md).
At each step the first three terms on the right all have the old
positive coefficient. The fourth has that coefficient or zero before
its factor of two. This proof handles repeated and dependent entries.

Since \(w(T)>0\) is independent of the progression, the
[same sieve](Dec30APPrime.lean) applies. For every positive sequence
\(F(j)\le B^j\) at \(j\ge1\) and every fixed integer \(C\ge0\),
the joint event occurs at arbitrarily large primes also satisfying
\[
     j\mid p-1,\quad p\mid F(j)\quad\Longrightarrow\quad j^2>C^2p .
\]

## Prescribing a character

Let \(f\) take values in \(\mathbb Z/3\) on nonzero integers and
satisfy \(f(ab)=f(a)+f(b)\). On any finite list of nonzero integers
we can [realize](Dec30APRealize.lean) the test
\(x\text{ is a cube modulo }p\iff f(x)=0\), with all entries units.
If necessary, when all prescribed values vanish, replace \(f\) by
the valuation modulo three at a fresh prime. Choose \(m\) with
\(f(m)\ne0\). For each \(x\) put into \(T\) the unique one of
\(x,mx,m^2x\) on which \(f\) vanishes. The [character calculation](Dec30APMark.lean)
gives \(\mathrm{Out}(T,m)\). The prime just proved to exist gives
the required [equivalences](Dec30APShift.lean).

## Choosing the character

Each rational noncube integer has a [prime valuation](Dec30APSeparate.lean)
nonzero modulo three. Choose one such character \(g\) for one entry.
If there are no entries in its kernel, we are done. On the remaining
nonempty proper subset in its kernel, choose \(f\) inductively
detecting strictly more than two thirds of that weight.
All three of \(f,f+g,f-g\) agree on this subset. On the complement
exactly two of them detect each entry. The [average](Dec30APAverage.lean)
detection weight therefore exceeds two thirds of the total.

For a toric row the class tested by the common multiplier on \(A,B\)
is represented by \(AB^2\). These results allow a short initial block
to exclude any prescribed finite set of nontrivial candidates.
They give no upper bound on the classes of new rows constructed
by interpolation.
