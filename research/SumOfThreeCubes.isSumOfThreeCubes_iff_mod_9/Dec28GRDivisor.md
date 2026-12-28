# A finite divisor test for every rational proportionality

[Dec28GRDivisor.lean](Dec28GRDivisor.lean) proves
`ThreeCubesResearch.GRMoving.shared_iff` with printed axioms
propext, Classical.choice and Quot.sound. For integers $n\ne0$
a pair counted by the [general theorem](Dec28GRMoving.md) exists
if and only if the following test succeeds.

1. Run through all signed factorizations $pqm=108n$ with $(p,q)=1$.
   Skip $h=(3q)^3-p^3=0$.
2. Run through $81aBC=hm$. Require
   $$
         4q\mid C-B-2qpa,\qquad 4p\mid C+B-2pqa .
   $$
3. Check whether the rational number
   $$
        \frac{a^3}4+
        \frac{81a(B^2+C^2)+2m((3q)^3+p^3)}{432p^2q^2}
   $$
   is the cube of an integer $Y$.

If the test succeeds, set $i=(C-B-2qpa)/(4q)$ and
$j=(C+B-2pqa)/(4p)$. The source and target triples are
$$
     (i,-pa-i,pY),\qquad (j,-qa-j,qY).
$$
This construction and its converse are included in the proof.
The size of $|hm|$ is $O(|n|^3)$ since $|p|,|q|\le108|n|$
and $|pm|,|qm|\le108|n|$. Consequently the ordinary divisor
bound gives $O_\epsilon(|n|^\epsilon)$ cube tests on paper.
This estimate counts the tests, excluding the cost of discovering
the factors. Failure of this test says nothing about pairs with
different directions.
