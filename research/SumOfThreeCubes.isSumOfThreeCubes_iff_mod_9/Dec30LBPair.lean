import Dec30LBCoordinates

/-! Maximal alignment ensures that the remaining two coordinates are primitive. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

def PairUnit (N : ℕ) (x y : ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ N → (p:ℤ) ∣ x → (p:ℤ) ∣ y → False

def Edge (P : ℕ → Vec) (q N : ℕ) (W : Vec) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ N → ¬ along P (q*p) W

theorem along.deeper (f : Profile M P) (u : along P q X) (e : (p:ℤ) ∣ a) (hq : 0 < q) (hp : 0 < p) :
    along P (q*p) (a • X) := by
  obtain ⟨r,rfl⟩ := e
  rw [mul_smul]
  exact along.raise f (u.mul r) _ hq hp

theorem along.here (P : ℕ → Vec) (q : ℕ) : along P q (P q) := by
  intro i j
  rw [mul_comm,sub_self]
  exact dvd_zero _

theorem Coordinates.unit (d : Coordinates W U V (P (q*N)) q c a x y)
    (f : Profile M P) (h : 0 < q) (g : q.Coprime M) (n : 0 < N) (b : N.Coprime M)
    (w : along P q W) (u : along P q U) (v : along P q V)
    (e : Edge P q N W) (m : N.Coprime c.natAbs) : PairUnit N x y := by
  intro p pr pn i j
  have ye := along.descend f (along.here P (q*N)) (Nat.mul_dvd_mul_left q pn) (Nat.mul_pos h n)
  have ax : along P (q*p) (a • W) := by
    rw [show a • W = c • P (q*N) - y • V - x • U from by rw [d.eqn];abel]
    exact ((ye.mul c).sub (along.deeper f v j h pr.pos)).sub (along.deeper f u i h pr.pos)
  have z : (p:ℤ) ∣ a := by
    by_contra ne
    have k := pr.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr ne)
    exact e p pr pn (cancel f ax w h pr.pos (by simpa [Int.isCoprime_iff_nat_coprime] using k))
  obtain ⟨T,t⟩ := f.unit _ (Nat.mul_pos h n) (g.mul_left b)
  have low := t.of_dvd (Int.natCast_dvd_natCast.mpr (dvd_mul_of_dvd_right pn q))
  apply pr.coprime_iff_not_dvd.mp (m.of_dvd_left pn)
  apply Int.natCast_dvd.mp
  apply unit_cancel low
  intro l
  rw [←smul_eq_mul,←Pi.smul_apply,d.eqn]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_left z _) (dvd_mul_of_dvd_left i _))
    (dvd_mul_of_dvd_left j _)

#print axioms Coordinates.unit

end
end ThreeCubesResearch.LB
