import Dec30QCPatchVector
import Dec29SevenLine

/-! A short observable on the two congruence lines, retaining control of the nonzero normal component. -/
namespace ThreeCubesResearch.QC

namespace Patch
noncomputable section
open Stride DyadicCount FX.Mesh
variable {n D K w c z t : ℤ} {A U V W v N : Vec} {T : ℕ → Vec}
variable {Z X p q d B Q L C G G₀ r g h : ℕ}

variable {Y : ℕ} {u : Vec}

def lift (r G₀ Q : ℕ) (t : ℤ) (A v : Vec) : Vec :=
  ((r:ℤ)*G₀) • v - (t*(Q:ℤ)^2) • Grad A

theorem lift_gap (i : Fin 3) :
    gap A (lift r G₀ Q t A v) i=(r:ℤ)*G₀*gap A v i := by
  simp [lift,gap,Grad]
  ring

theorem lift_right (h : Seven.parallel (Q^2) v U) :
    Seven.parallel (Q^2) (lift r G₀ Q t A v) U := by
  obtain ⟨c,w⟩ := h
  refine ⟨(r:ℤ)*G₀*c,fun i => ?_⟩
  rw [show lift r G₀ Q t A v i-r*(G₀:ℤ)*c*U i^2=
    (r:ℤ)*G₀*(v i-c*U i^2)-(↑(Q^2:ℕ):ℤ)*(t*A i^2) by simp [lift,Grad];ring]
  exact dvd_sub (dvd_mul_of_dvd_right (w i) _) (dvd_mul_right _ _)

theorem lift_left (d : g ∣ r) : Seven.parallel (G₀*g) (lift r G₀ Q t A v) A := by
  refine ⟨-(t*(Q:ℤ)^2),fun i => ?_⟩
  rw [show lift r G₀ Q t A v i- -(t*(Q:ℤ)^2)*A i^2=
    (↑(G₀*r:ℕ):ℤ)*v i by simp only [lift,Grad,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Nat.cast_mul];ring]
  exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr (Nat.mul_dvd_mul_left G₀ d)) _

theorem blend (l : Seven.parallel G u A) (r : Seven.parallel B u U)
    (e : ∀ i, (G:ℤ) ∣ A i-D*V i) (w : ∀ i, (B:ℤ) ∣ V i-U i)
    (c : G.Coprime B) : Seven.parallel (G*B) u V := by
  obtain ⟨x,f⟩ := l
  obtain ⟨y,g⟩ := r
  apply Seven.line_crt (by simp : (↑(G*B:ℕ):ℤ)=(G:ℤ)*B)
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using c))
    (isCoprime_one_right : IsCoprime (B:ℤ) 1) (c:=x*D^2) (b:=y)
  · intro i
    rw [show u i-x*D^2*V i^2=u i-x*A i^2+x*(A i-D*V i)*(A i+D*V i) by ring]
    exact dvd_add (f i) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (e i) _) _)
  · intro i
    rw [show 1*u i-y*V i^2=u i-y*U i^2-y*(V i-U i)*(V i+U i) by ring]
    exact dvd_sub (g i) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (w i) _) _)

structure Lifted (A U v u : Vec) (d C Y G₀ Q Z r g : ℕ) : Prop where
  chosen : Chosen (d*G₀) Z r g
  left : Seven.parallel (G₀*g) u A
  right : Seven.parallel (Q^2) u U
  proj : ∀ i, gap A u i=(r:ℤ)*G₀*gap A v i
  short : (Z:ℤ)*sz u^3 ≤ 8*((Y:ℤ)^2+((10:ℤ)*C^2)^3)*(↑(G₀*g*Q^2:ℕ):ℤ)^2

theorem lifted (s : Normalized G₀ Z Y L Q) (v0 : Projected A U v C L Q)
    (l : sz A ≤ L) (a : A 0^2=(L:ℤ)^2)
    (z : 4 ≤ Z) (hd : 0 < d) (hl : X^200 ≤ Z)
    (xp : 2 ≤ X) (small : d*G₀ ≤ 2^X) :
    ∃ r g u, Lifted A U v u d C Y G₀ Q Z r g := by
  have pl := s.lpos
  have pg := s.gpos
  have pq : 0 < Q := Nat.pos_of_ne_zero (by
    intro k
    have := s.lo
    rw [k,mul_zero] at this
    exact (not_le.mpr (mul_pos pg (pow_pos s.zpos 100))) this)
  obtain ⟨r,g,c,t,e⟩ := choice z (mul_pos hd pg) hl xp small ((G₀:ℤ)*v 0)
    (show 0 < (Q:ℤ)^2*L^2 by positivity)
  refine ⟨r,g,lift r G₀ Q t A v,c,lift_left c.div,lift_right v0.line,fun i => lift_gap i,?_⟩
  push_cast
  apply vector_size s c l a v0 _ (fun i => lift_gap i)
  rw [show lift r G₀ Q t A v 0=r*((G₀:ℤ)*v 0)-t*((Q:ℤ)^2*L^2) by
    simp [lift,Grad,a];ring]
  exact e

#print axioms lifted
#print axioms blend

end
end Patch

end ThreeCubesResearch.QC
