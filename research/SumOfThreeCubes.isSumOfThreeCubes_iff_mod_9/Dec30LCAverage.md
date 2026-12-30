# Finite uniform averages suffice

The [asymptotic criterion](Dec30LCAsymptotic.lean) checks the
passage from the density input to the signed representation.
It continues [the finite test](Dec30LCDensity.md). The remaining
input is now a limit on finite uniform distributions.

At a fixed signed level \(n\), write \(E\) for the positive integers
coprime to \(3|n|\). For a compatible row, let \(\mathcal C(q)\)
be the integral triples congruent to \(T(q)\) modulo \(q\) and
representing \(n\) modulo \(q^2\). For each real \(t>0\) take the event
that the cubed maximum norm exceeds \(t q^4\) for every point of
\(\mathcal C(q)\) and for every nonzero difference of its points.
Here \(t\) is the cube of the real threshold for normalized length.

The assumption [Asymptotic](Dec30LCAsymptotic.lean) asks for the
following. For any sequence of finite nonempty \(A_i\subset E\) with
\(\min A_i\ge i\), suppose for each prime \(p\in E\) the expectations
of \(g(q)\) and \(g(p^3q)\) on \(A_i\) differ by \(o(1)\) uniformly
over \(0\le g\le1\). Then the event above has probability tending to
zero on \(A_i\) for each fixed \(t>0\). This is a special case of
[the paper density argument](Dec29FXAffineRigid.md). Its proof
remains outside Lean.

## Construction of the samples

The checked version uses a divisor box. Let
\[
      L_i=\left(\prod_{y\in E,\ y\le i}y\right)^i,\qquad
      A_i=\{r_i x^3:x\mid L_i,\ x>0\},
\]
where \(r_i\in E,\ r_i\ge i\) is arbitrary. For \(i\ge p\) the
power \(p^i\) divides \(L_i\). Every divisor \(x\) of \(L_i\)
prime to \(p\) gives \(i\) distinct divisors \(p^j x\),
\(0\le j<i\). Different \(x\)'s give disjoint lists by
[prime cancellation](Dec30LCFace.lean). If \(p\mid x\) the
element \(r_i x^3\) also belongs to \(p^3 A_i\). Consequently
\[
              i\,\#(A_i\setminus p^3 A_i)\le \# A_i .
\]
See [lost_count](Dec30LCDivisors.lean). The difference of the two
averages is at most the fraction lost, by cancelling the common
terms. [Folner.tv](Dec30LCAverage.lean) checks convergence uniformly
in \(g\).

If the [finite density test](Dec30LCDensity.lean) fails at scale
\(m\), choose \(r_i\) using the test set consisting of the cubes of
the positive divisors of \(L_i\). Then the separated fraction in
\(A_i\) is at least \(1/4\) at \(t=2^{-4H}\) with
\(H=65536m^4\). This contradicts the assumed limit. See
[Sparse.density](Dec30LCFolner.lean) and
[represents_of_asymptotic](Dec30LCAsymptotic.lean).
The hypothesis that there is one compatible row with uniformly
bounded critical height is still required.
