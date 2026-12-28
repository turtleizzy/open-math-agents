# Exact rigidity at 3 and 81

[Dec28GRThree.lean](Dec28GRThree.lean) proves
`ThreeCubesResearch.GRThree.rigid`. Its printed axioms and those of the
auxiliary theorems are subsets of propext, Classical.choice and Quot.sound.

Suppose two integral triples have levels 3 and 81 and satisfy
$$
       (X+Z)y=(x+z)Y .
$$
Then $(X,Z,Y)=(3x,3z,3y)$ or $(3z,3x,3y)$. This concerns all
solutions, without any coordinate bound. In particular a primitive
source is impossible. It complements the
[general density bound](Dec28GRMoving.md) with a specific level where
**every** rescaling is ruled out except the trivial one.

Write $a=-(x+z)$, $e=x-z$, $d=X-Z$ and $R=4y^3-a^3$.
The equation $R-3ae^2=12$ modulo nine implies $a\equiv1\bmod 3$ and
$3\mid e$. Thus $(a,y)=1$ since $a\mid y^3-3$. It follows that
$X+Z=-pa$ and $Y=py$ with integral $p$. The source equation gives
$$
   p\mid81,\qquad p(p^2R-3ad^2)=324,\qquad
                     p(p^2(4+ae^2)-ad^2)=108 .
$$
Consequently $p\mid27$.

* $p=1,-27$ contradict the two equations involving $R$ modulo seven.
* $p=-3,9,-9,27$ force $ad^2\equiv18,15,12,23\bmod27$, respectively.
  Each contradicts $a\equiv1\bmod 3$.
* $p=-1$ gives $abc=28$, where $b=(d-e)/2$, $c=(d+e)/2$ are
  integers by parity. Enumerating $a,b$ with $ab\mid28$,
  $a\equiv1\bmod3$ and $c-b\equiv a\bmod2$ leaves
  $y^3\in\{550,136,10,5491,127\}$. None is a cube modulo 313.
* At $p=3$, equality of the sums and sums of cubes of the two
  pairs after scaling determines their unordered entries.

The modular and divisor tests use kernel reduction of finite propositions.
They do not assume that all triples at either level have been found.
