import Dec29DyadicCountPrime
import Dec29FXMeshBasis

/-! Canonical factor supported on the prime divisors of a fixed denominator. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

def part (D : ℤ) (q : ℕ) : ℕ :=
  if h : 0 < q then Classical.choose (show ∃ b, ∃ g, Cut D q g b from by
    obtain ⟨g,b,e⟩ := cut D h
    exact ⟨b,g,e⟩)
  else 0

theorem part_spec (D : ℤ) (h : 0 < q) : ∃ g, Cut D q g (part D q) := by
  unfold part
  rw [dif_pos h]
  have k : ∃ b, ∃ g, Cut D q g b := by
    obtain ⟨g,b,e⟩ := cut D h
    exact ⟨b,g,e⟩
  exact Classical.choose_spec k

theorem part_eq (h : Cut D q g b) : part D q = b := by
  have p : 0 < q := h.eq ▸ Nat.mul_pos h.gp h.bp
  obtain ⟨w,f⟩ := part_spec D p
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.mp (f.next h dvd_rfl).2)
    (Int.natCast_dvd_natCast.mp (h.next f dvd_rfl).2)

theorem part_pos (D : ℤ) (h : 0 < q) : 0 < part D q := by
  obtain ⟨_,t⟩ := part_spec D h
  exact t.bp

theorem part_dvd (D : ℤ) (h : 0 < q) : part D q ∣ q := by
  obtain ⟨g,t⟩ := part_spec D h
  exact ⟨g,t.eq.symm.trans (mul_comm ..)⟩

theorem part_power (D : ℤ) (h : 0 < q) : ∃ k : ℕ, part D q ∣ D.natAbs^k := by
  obtain ⟨_,t⟩ := part_spec D h
  obtain ⟨k,d⟩ := t.power
  exact ⟨k,by simpa [Int.natCast_dvd,Int.natAbs_pow] using d⟩

theorem part_coprime (h : 0 < q) (e : D.natAbs.Coprime E.natAbs) :
    (part D q).Coprime (part E q) := by
  obtain ⟨k,d⟩ := part_power D h
  obtain ⟨j,w⟩ := part_power E h
  exact Nat.Coprime.of_dvd_left d (Nat.Coprime.of_dvd_right w (e.pow k j))

theorem part_one (D : ℤ) : part D 1 = 1 :=
  Nat.eq_one_of_dvd_one (part_dvd D Nat.one_pos)

theorem part_mul (D : ℤ) (p : 0 < q) (s : 0 < r) :
    part D (q*r) = part D q * part D r := by
  obtain ⟨g,t⟩ := part_spec D p
  obtain ⟨f,u⟩ := part_spec D s
  obtain ⟨k,d⟩ := t.power
  obtain ⟨j,w⟩ := u.power
  refine part_eq (g:=g*f) ⟨?_,Nat.mul_pos t.gp u.gp,Nat.mul_pos t.bp u.bp,?_,k+j,?_⟩
  · rw [mul_mul_mul_comm, t.eq,u.eq]
  · rw [Nat.cast_mul];exact t.dg.mul_right u.dg
  rw [Nat.cast_mul,pow_add]
  exact mul_dvd_mul d w

theorem family_estimate (h : Family n D A C T) (p : 0 < q) :
    sz (T q) ≤ C*q*(part D q).sqrt := by
  obtain ⟨_,_,_,c,_,_,_,b⟩ := h.data q p
  rw [part_eq c]
  exact FX.Mesh.bound b

#print axioms part_mul
#print axioms family_estimate

end
end ThreeCubesResearch.HA
