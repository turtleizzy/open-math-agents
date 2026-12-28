import Dec28CycloBase

/-! The lower order terms are uniformly small once the shift dominates the square of the pair sum. -/
namespace ThreeCubesResearch.CycloGap

def J (P D A G i n l p r e : ℤ) :=
  (4*i*G^2*P)*(p*r) + (-4*i*G^2*D)*(p^2*r) + (36*P*D^2*A^2*l)*p^2 +
    (36*P*D^2*A*l^2)*(p*e)+(-12*n*P*D^2)*r
def Jmax (P D A G i n l : ℤ) :=
  |4*i*G^2*P| + |(-4)*i*G^2*D| + |36*P*D^2*A^2*l| +
    |36*P*D^2*A*l^2| + |(-12)*n*P*D^2|

variable {p r e W P D A G i n l t : ℤ}

theorem J_bound (P D A G i n l : ℤ) (hr : 1≤r) (hp : r≤|p|) (he : p^2≤|e|) :
    |J P D A G i n l p r e|≤Jmax P D A G i n l*|p| *|e| := by
  have pp : 1≤|p| := hr.trans hp
  have px : |p|≤p^2 := by nlinarith only [pp,sq_abs p]
  have pe : |p|≤|e| := px.trans he
  have h1 : |p*r|≤|p| *|e| := by
    rw [abs_mul, abs_of_nonneg (show 0≤r by omega)]
    gcongr;omega
  have h2 : |p^2*r|≤|p| *|e| := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg p),abs_of_nonneg (show 0≤r by omega),mul_comm]
    gcongr
  have h3 : |p^2|≤|p| *|e| :=
    (abs_of_nonneg (sq_nonneg p)).le.trans (he.trans
      (le_mul_of_one_le_left (abs_nonneg _) pp))
  have h4 : |r|≤|p| *|e| := by
    rw [abs_of_nonneg (show 0≤r by omega)]
    exact (hp.trans pe).trans (le_mul_of_one_le_left (abs_nonneg _) pp)
  have add {X Y a b : ℤ} (hx : |X|≤a*(|p| *|e|)) (hy : |Y|≤b*(|p| *|e|)) :
      |X+Y|≤(a+b)*(|p| *|e|) := (abs_add_le _ _).trans (by rw [add_mul];gcongr)
  have mul (u : ℤ) {x : ℤ} (h : |x|≤|p| *|e|) :
      |u*x|≤|u| *(|p| *|e|) := by rw [abs_mul];gcongr
  unfold J Jmax
  rw [mul_assoc _ |p|]
  exact add (add (add (add (mul _ h1) (mul _ h2)) (mul _ h3))
    (mul _ (abs_mul p e).le)) (mul _ h4)

theorem rewrite_residual (h : residual P D A G i n l p r W t=0) :
    p*E P D p W*t^2+2*p*R P D G i p*t+12*P*D^2*l^3*E P D p W^2+
      J P D A G i n l p r (E P D p W)=0 := by
  unfold residual L at h
  unfold J
  linear_combination h

#print axioms J_bound

end ThreeCubesResearch.CycloGap
