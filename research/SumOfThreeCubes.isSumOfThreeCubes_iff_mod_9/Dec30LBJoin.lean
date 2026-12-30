import Dec30LBPair

/-! Linear combinations at two coprime extensions of a fixed modulus. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}

variable {u v t₀ : ℤ}

theorem join (f : Profile M P) (i : along P (q*b) X) (j : along P (q*d) X)
    (p : 0 < q) (h : b.Coprime d) (pb : 0 < b) (pd : 0 < d) : along P (q*b*d) X := by
  have g := (near.change (X:=X) (f.coherent _ _ (dvd_mul_right (q*b) d) (by positivity))).mpr i
  have y := (near.change (X:=X) (f.coherent _ (q*b*d)
    (show q*d ∣ q*b*d by rw [mul_right_comm q];exact dvd_mul_right ..) (by positivity))).mpr j
  intro a t
  obtain ⟨l,e⟩ := g a t
  rw [e]
  obtain ⟨z,s⟩ := y a t
  rw [e,Nat.cast_mul,Nat.cast_mul] at s
  have u : (b:ℤ)*l = (d:ℤ)*z :=
    mul_left_cancel₀ (by positivity : (q:ℤ) ≠ 0) (by linarith)
  have cp : IsCoprime (d:ℤ) (b:ℤ) := by simpa [Int.isCoprime_iff_nat_coprime] using h.symm
  rw [Nat.cast_mul]
  exact mul_dvd_mul (dvd_refl _) (cp.dvd_of_dvd_mul_left ⟨z,u⟩)

theorem mix (f : Profile M P) (g : Coordinates W U V (P (q*N)) q c a x y)
    (e : along P q W) (i : along P q U) (j : along P q V)
    (d : b ∣ N) (hq : 0 < q) (hn : 0 < N) (l : (b:ℤ) ∣ z - t₀*a)
    (h : (b:ℤ) ∣ u - t₀*x) (k : (b:ℤ) ∣ v - t₀*y) :
    along P (q*b) (z • W + u • U + v • V) := by
  have r := along.descend f (along.here P (q*N)) (Nat.mul_dvd_mul_left q d) (Nat.mul_pos hq hn)
  have hb := Nat.pos_of_dvd_of_pos d hn
  rw [show z • W + u • U + v • V =
      t₀ • c • P (q*N) + (z-t₀*a) • W + (u-t₀*x) • U + (v-t₀*y) • V by
    rw [g.eqn];simp only [smul_add,sub_smul,mul_smul];abel]
  exact (((((r.mul c).mul t₀).add (along.deeper f e l hq hb)).add (along.deeper f i h hq hb))).add
    (along.deeper f j k hq hb)

#print axioms join
#print axioms mix

end
end ThreeCubesResearch.LB
