import Dec30QCTunnelUniform

/-! The integer numerator records the charge of every compatible tangent lift. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

open Rotor
attribute [local instance] Rotor.threeSize

variable {P : Base} {J H S m : ℕ} {r s t : ℤ}


structure Record (P : Base) (S H J m : ℕ) (n D K : ℤ) (A : Vec) (F : ℕ → Vec)
    (X : ℕ) (v : Pt) (r : ℤ) : Prop where
  ends : Heads P S H J X r
  nz : active v → r ≠ 0
  lift : ∀ U, Anchor n D A U (X^2) F → (X:ℤ)^4 ∣ (m:ℤ)*charge D K A U v-r

theorem cost_short (pk : 0 < K) (pl : 0 < L) (le : |a| ≤ L*X) :
    |K*a| ≤ (↑(K.natAbs*L.natAbs:ℕ):ℤ)*X := by
  rw [abs_mul,Nat.cast_mul,Int.natCast_natAbs,Int.natCast_natAbs,
    abs_of_pos pk,abs_of_pos pl,mul_assoc]
  exact mul_le_mul_of_nonneg_left le pk.le

theorem encode (f : Row n F) (pr : Primes p q) (pk : 0 < K) (pl : 0 < L)
    (h : Keys n D A F p q K) (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A)
    (b : Budget F D A (K.natAbs*L.natAbs) C N) (u : Uniform P C S H J m)
    (mx : Smooth p q X) (fr : Free P (X^4)) (hi : N < X^2) (jx : J ≤ X)
    (big : 3*(m:ℤ)*K^2*L < X) (v : Pt) (fv : Fits A F L X v) :
    ∃ r, Record P S H J m n D K A F X v r := by
  have px := smooth_pos pr mx
  obtain ⟨U,z⟩ := anchor f b (P.prime 0) (cp 0) (pow_pos px 2)
  obtain ⟨t,d⟩ := h.pick pr mx z fv.1
  have i := d.input z f cp fr b hi
    (cost_short pk pl ((left _).trans fv.2)) (cost_short pk pl ((right _).trans fv.2))
  obtain ⟨r,e,hr⟩ := u.run i fr jx
  change (X:ℤ)^4 ∣ m*charge D K A U v-r at e
  refine ⟨r,hr,?_,?_⟩
  · intro av er
    rw [er,sub_zero] at e
    exact h.protect pr pk (by exact_mod_cast u.pm) mx z av fv big
      ((pow_dvd_pow _ (by decide : 2 ≤ 4)).trans e)
  · intro W hw
    have c := charge_change d z hw
    rw [show (m:ℤ)*charge D K A W v-r=
      (m*charge D K A U v-r)-m*(charge D K A U v-charge D K A W v) by ring]
    exact dvd_sub e (dvd_mul_of_dvd_right c _)

theorem records (f : Row n F) (pr : Primes p q) (pk : 0 < K) (pl : 0 < L)
    (h : Keys n D A F p q K) (cp : ∀ j, MeshSharp.AtPrime F (P.p j) D A)
    (b : Budget F D A (K.natAbs*L.natAbs) C N) (u : Uniform P C S H J m)
    (pa : Free P p) (qa : Free P q) :
    ∃ L0 : ℕ, ∃ g : ℕ → Pt → ℤ, ∀ X : ℕ, Smooth p q X → L0 ≤ X →
      ∀ v, Fits A F L X v → Record P S H J m n D K A F X v (g X v) := by
  let M := 3*(m:ℤ)*K^2*L
  let L0 := N+J+M.natAbs+1
  have each (X : ℕ) (mx : Smooth p q X) (large : L0 ≤ X) (v : Pt) (fv : Fits A F L X v) :
      ∃ r, Record P S H J m n D K A F X v r := by
    have nx : N < X := by unfold L0 at large; omega
    have jx : J ≤ X := by unfold L0 at large; omega
    have big : M < (X:ℤ) := by unfold L0 at large; omega
    exact encode f pr pk pl h cp b u mx (smooth_free pa qa (mx.pow 4))
      (nx.trans_le (Nat.le_self_pow (by decide) _)) jx big v fv
  choose! g hg using each
  exact ⟨L0,g,hg⟩

#print axioms records

end
end Tunnel

end ThreeCubesResearch.QC
