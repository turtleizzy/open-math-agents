import Dec27CyOrder
import Dec27CyTwo

/-! Integer representations as normalized order-three matrices. -/
namespace ThreeCubesResearch.CycleMatrix
open ThreeFactors NormGrid
noncomputable section

variable {θ ω : ℂ} {n a b d : ℤ} {A B C : Vec ℤ}

structure Orbit (n : ℤ) (θ ω : ℂ) (a b d : ℤ) (A B C : Vec ℤ) : Prop where
  left : Allowed n a
  right : Allowed n b
  divA : a ∣ N n A
  divB : b ∣ N n B
  sign : (triple n A B C).s= -(a*b)*d
  cycle : shift θ ω a b A B C ^ 3=1

theorem read_at (hn : ReciprocalPlane.Noncube n) (hθ : θ^3=n) (hω : ω^2+ω+1=0)
    (hd : d≠0) (ha : Allowed n a) (hb : Allowed n b)
    (hs : (triple n A B C).s= -(a*b)*d) :
    shift θ ω a b A B C ^ 3 = 1 ↔
      (triple n A B C).t=0 ∧ defect n a b A B C=0 := by
  have h0 : θ≠0 := by
    rintro rfl
    have z : n=0 := by simpa using hθ.symm
    exact hn 0 (by simpa using z)
  have h1 : a≠0 := by have := ha.1;omega
  have h2 : b≠0 := by have := hb.1;omega
  apply order_three hθ hω h0 h1 h2
  intro hb
  have e := zero_vec (k:=1) hn one_ne_zero (U:=B) (by rw [hb,mul_zero])
  simp [e,triple,mul,null,h1,h2,hd] at hs

theorem orbit_iff (hn : ReciprocalPlane.Noncube n) (hθ : θ^3=n) (hω : ω^2+ω+1=0)
    (hd : d≠0) :
    Orbit n θ ω a b d A B C ↔ System n a b d A B C := by
  constructor
  · intro h
    obtain ⟨u,v⟩ := (read_at hn hθ hω hd h.left h.right h.sign).mp h.cycle
    exact ⟨h.left,h.right,h.divA,h.divB,h.sign,u,v⟩
  intro h
  exact ⟨h.left,h.right,h.divA,h.divB,h.lin,
    (read_at hn hθ hω hd h.left h.right h.lin).mpr ⟨h.quad,h.balance⟩⟩

theorem orbit_criterion (hn : ReciprocalPlane.Noncube n)
    (hθ : θ^3=n) (hω : ω^2+ω+1=0) :
    SumOfThreeCubes.IsSumOfThreeCubes n ↔
      ∃ a b A B C, Orbit n θ ω a b 1 A B C := by
  simp only [ThreeFactors.criterion hn,orbit_iff hn hθ hω one_ne_zero]

#print axioms orbit_criterion

end
end ThreeCubesResearch.CycleMatrix
