import Dec30QCSolidDivide

/-! Scale, difference and cancellation in the cubic order. -/
namespace ThreeCubesResearch.QC

namespace Cox

open NormGrid

variable {K : Type*} [CommRing K]

def delta (P Q : Vec K) : Vec K := ⟨P.r-Q.r,P.s-Q.s,P.t-Q.t⟩
def plane (s : K) : Vec K := ⟨s,-1,0⟩
def scalar (u : K) : Vec K := ⟨u,0,0⟩

theorem sc_delta (u : K) (P Q : Vec K) :
    sc u (delta P Q) = delta (sc u P) (sc u Q) := by
  apply Vec.ext <;> simp [sc,delta,mul_sub]

theorem sc_scalar (u v : K) : sc u (scalar v) = scalar (u*v) := by
  simp [sc,scalar]

theorem mul_delta (n : K) (P U V : Vec K) :
    mul n P (delta U V) = delta (mul n P U) (mul n P V) := by
  apply Vec.ext <;> simp only [mul,delta] <;> ring

theorem mul_adj' (n : K) (P : Vec K) : mul n P (adj n P)=scalar (N n P) := by
  rw [NormGrid.mul_comm,FX.Unitary.mul_adj]
  rfl

theorem sc_mul (n k : K) (P Q : Vec K) : mul n P (sc k Q)=sc k (mul n P Q) := by
  rw [NormGrid.mul_comm,mul_sc,NormGrid.mul_comm]

theorem sc_sc (u v : K) (P : Vec K) : sc u (sc v P)=sc (u*v) P := by
  simp [sc,_root_.mul_assoc]

theorem sc_one (P : Vec K) : sc 1 P=P := by simp [sc]

theorem sc_ev (u x : K) (P : Vec K) : ev x (sc u P)=u*ev x P := by
  simp only [ev,sc]
  ring

theorem swap (n : K) (P D V : Vec K) : mul n P (mul n D V) = mul n D (mul n P V) := by
  rw [←FX.Unitary.mul_assoc,NormGrid.mul_comm n P D,FX.Unitary.mul_assoc]

theorem cancel_adj (n : K) (P Q : Vec K) :
    mul n (mul n P Q) (adj n P) = sc (N n P) Q := by
  rw [FX.Unitary.mul_assoc,NormGrid.mul_comm n P,adj_cancel]

variable [IsDomain K]

theorem sc_inj' {u : K} (hu : u ≠ 0) {P Q : Vec K} (e : sc u P=sc u Q) : P=Q :=
  Vec.ext (mul_left_cancel₀ hu (congrArg Vec.r e)) (mul_left_cancel₀ hu (congrArg Vec.s e))
    (mul_left_cancel₀ hu (congrArg Vec.t e))

theorem cancel {n : K} {P U V : Vec K} (hp : N n P ≠ 0)
    (e : mul n P U=mul n P V) : U=V := by
  apply sc_inj' hp
  rw [←cancel_adj,←cancel_adj n P V,e]

#print axioms cancel_adj
#print axioms cancel

end Cox

end ThreeCubesResearch.QC
