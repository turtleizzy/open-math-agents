import Dec30QCTunnelGrid
import Dec30QCTunnelRelation

/-! An unbounded connected component of balanced sites contradicts the cubic lower bound. -/
namespace ThreeCubesResearch.QC

namespace Tunnel
open Stride DyadicCount Axes
noncomputable section
variable {n D K L H M C R : ℤ} {A U W Z : Vec} {F : ℕ → Vec} {p q X Y B N i j : ℕ}

variable {u v w : Pt} {a b c : ℤ}

variable {g : ℕ → Pt → ℤ} {r s t : ℤ}

theorem area_active (a : area u v ≠ 0) : active u := by
  by_contra h
  unfold active at h
  push Not at h
  exact a (by simp [area,h.1,h.2])

theorem Table.cost (tr : Table p q A F K L R N g) (pr : Primes p q)
    (mx : Smooth p q X) (nx : N ≤ X) (fx : Fits A F L X u) (au : active u)
    (read : Reads g X u r s t) (tn : t ≠ 0) :
    (X:ℤ) ≤ R*(|r| +|s|)*L := by
  have xp := smooth_pos pr mx
  have hi : |g X u| ≤ (|r| +|s|)*(L*X) := by
    apply (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ |t| from abs_pos.mpr tn)).trans
    unfold Reads at read
    rw [← abs_mul,read,add_mul]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left ((left _).trans fx.2) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ((right _).trans fx.2) (abs_nonneg _))
  have lo := (tr.lo _ mx nx _ fx au).trans (mul_le_mul_of_nonneg_left hi tr.pos.le)
  apply (le_self_pow₀ (by omega : (1:ℤ) ≤ X) (by decide : (2:ℕ) ≠ 0)).trans
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℤ) < X)
  linear_combination lo

def Zone (p q N : ℕ) (A : Vec) (F : ℕ → Vec) (C : ℤ) (s : Site) :=
  N ≤ rad s ∧ Firm A F C (scale p q s)

theorem Table.block (tr : Table p q A F K L R N g) (f : Row n F)
    (pr : Primes p q) (pk : 0 < K) (pc : 0 < C) (lc : C < L)
    (det : Restricted p q A F K) {J : ℕ} (le : N ≤ J) :
    ¬Unbounded (Zone p q J A F C) := by
  rintro ⟨x,hx,path⟩
  let X := scale p q x
  have mx : Smooth p q X := scale_smooth _
  have nx : N ≤ X := (le.trans hx.1).trans (above pr x).le
  obtain ⟨u,v,fu,fv,a⟩ := pair hx.2 (smooth_pos pr mx) pc lc
  let r := g X u*v.2-g X v*u.2
  let s := u.1*g X v-v.1*g X u
  let t := area u v
  have ru : Reads g X u r s t := by unfold Reads r s t area; ring
  have rv : Reads g X v r s t := by unfold Reads r s t area; ring
  let P (y : Site) := ∀ w : Pt, Fits A F L (scale p q y) w → Reads g (scale p q y) w r s t
  have px : P x := fun w fw => tr.carry f pr pk (pc.trans lc) det
    (selfspan pr mx) (selfspan pr mx) mx mx nx nx fu fv fw a ru rv
  have next (i j : Site) (hi : Zone p q J A F C i) (hj : Zone p q J A F C j)
      (h : Near i j) (pi : P i) : P j := by
    obtain ⟨u,v,fu,fv,a⟩ := pair hi.2 (smooth_pos pr (scale_smooth i)) pc lc
    have ij := span pr h
    have ji := span pr h.rev
    rw [comm j i] at ji
    exact fun w fw => tr.carry f pr pk (pc.trans lc) det ij ji (scale_smooth _)
      (scale_smooth _) ((le.trans hi.1).trans (above pr i).le)
      ((le.trans hj.1).trans (above pr j).le) fu fv fw a (pi _ fu) (pi _ fv)
  let limit := R*(|r| +|s|)*L
  obtain ⟨y,hy,linked,large⟩ := path limit.natAbs
  obtain ⟨w,z,fw,fz,area0⟩ := pair hy.2 (smooth_pos pr (scale_smooth y)) pc lc
  have read := linked P px next w fw
  have bound : (scale p q y:ℤ) ≤ limit := tr.cost pr (scale_smooth _)
    ((le.trans hy.1).trans (above pr y).le) fw (area_active area0) read a
  have far := large.trans_lt (above pr y)
  omega

#print axioms Table.block

end
end Tunnel

end ThreeCubesResearch.QC
