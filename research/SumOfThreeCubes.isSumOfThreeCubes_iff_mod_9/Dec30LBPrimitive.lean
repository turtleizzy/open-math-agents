import Dec30LBGain

/-! A large divisor of a prime power times a bounded multiplier retains high prime precision. -/
namespace ThreeCubesResearch.LB

open Finset
open scoped Classical

set_option maxHeartbeats 1600000

noncomputable section


open Stride FX.Mesh

variable {M q d k p s r t b N H A D C : ℕ} {P : ℕ → Vec}
variable {U V W X Y Z : Vec} {a x y z c : ℤ}


theorem primitive (f : Profile M P) (pa : 0 < A) (pq : 0 < q) (n : X ≠ 0)
    (u : along P q X) (z : tight A q X) :
    ∃ d : ℕ, ∃ W, d ∣ q ∧ q < d^3 ∧ indivisible W ∧ along P d W ∧ tight A d W := by
  obtain ⟨a,W,T,p,e,t⟩ := MeshSharp.primitive n
  let b := a.natAbs
  have e' : X = (b:ℤ) • W := by rw [show (b:ℤ) = a from Int.natAbs_of_nonneg p.le,e]
  rw [e'] at u z
  let g := q.gcd b
  have pg : 0 < g := Nat.gcd_pos_of_pos_left b pq
  have pb : 0 < b := Int.natAbs_pos.mpr p.ne'
  have bg : g ∣ b := Nat.gcd_dvd_right q b
  have eq : q / g * g = q := Nat.div_mul_cancel (Nat.gcd_dvd_left q b)
  have nz : indivisible W := ⟨T,t⟩
  have pdiv : 0 < q/g := (Nat.pos_of_mul_pos_right (by rw [eq];exact pq : 0 < q/g*g))
  have v := unscale (q:=q/g) f (b:=b) (W:=W) (by rw [eq]; exact u) pg bg pdiv
    (Nat.coprime_div_gcd_div_gcd pg)
  obtain ⟨l,j⟩ := gain (q:=q/g) pa pg (Nat.le_of_dvd pb bg) nz.ne (by rw [eq];exact z)
  rw [eq] at j
  exact ⟨q/g,W,⟨g,eq.symm⟩,j,nz,v,l⟩

theorem deep (ps : s.Prime) (bp : 0 < b) (v : q ∣ s^H*b) (e : s^k*b < q) : s^k ∣ q := by
  induction k generalizing q H with
  | zero => simp
  | succ k ih =>
    have l : s ∣ q := by
      by_contra h
      have dv := ((ps.coprime_iff_not_dvd.mpr h).pow_left H).symm.dvd_of_dvd_mul_left v
      exact e.not_ge ((Nat.le_of_dvd bp dv).trans (Nat.le_mul_of_pos_left b
        (pow_pos ps.pos _)))
    obtain ⟨d,rfl⟩ := l
    cases H with
    | zero =>
      simp only [pow_zero,one_mul] at v
      exact (e.not_ge ((Nat.le_of_dvd bp v).trans
        (Nat.le_mul_of_pos_left _ (pow_pos ps.pos _)))).elim
    | succ H =>
      rw [pow_succ',mul_assoc] at e v
      rw [pow_succ']
      exact Nat.mul_dvd_mul_left _ (ih (Nat.dvd_of_mul_dvd_mul_left ps.pos v)
        (lt_of_mul_lt_mul_left e (Nat.zero_le _)))

#print axioms primitive
#print axioms deep

end
end ThreeCubesResearch.LB
