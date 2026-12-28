import Dec28XSWindow
import Dec27CRLift

/-! Centered short representatives of the dyadic branch 3d² = u, d ≡ 1 (mod 4). -/
namespace ThreeCubesResearch.XS
namespace Branch

def center (x q : ℤ) : ℤ := if 2*(x%q) ≤ q then x%q else x%q-q

theorem center_spec (x : ℤ) {q : ℤ} (hq : 0 < q) :
    2*|center x q| ≤ q ∧ center x q ≡ x [ZMOD q] := by
  unfold center
  have a := Int.emod_lt_of_pos x hq
  have b := Int.emod_nonneg x hq.ne'
  split
  · exact ⟨by rw [abs_of_nonneg b]; omega,Int.mod_modEq ..⟩
  · exact ⟨by rw [abs_of_neg (by omega : x%q-q<0)]; omega,by simp [Int.ModEq]⟩

theorem centered_min {x y q : ℤ} (h : 2*|x| ≤ q) (e : x ≡ y [ZMOD q]) :
    |x| ≤ |y| := by
  by_contra! hy
  have t := Exchange.divisibility e.dvd ((abs_sub y x).trans_lt (by omega))
  exact hy.ne (congrArg abs (sub_eq_zero.mp t))

theorem lift {u : ℤ} (hu : 8 ∣ u-3) (j : ℕ) :
    ∃ t : ℤ, t%4=1 ∧ (2:ℤ)^(j+1) ∣ 3*t^2-u := by
  let f : ℤ → ℤ := fun x => 3*(1+4*x)^2-u
  obtain ⟨a,ha⟩ := CubicReturn.Line.affine_lift 2 8 3 f (by decide)
    (by norm_num [f]; omega)
    (fun x y => ⟨6*x+3*y,by simp only [f]; push_cast; ring⟩) j
  refine ⟨1+4*a,by omega,?_⟩
  rw [pow_succ']
  exact (mul_dvd_mul_right (by decide : (2:ℤ)∣8) _).trans (by simpa [f] using ha)

structure Root (u : ℤ) extends Short where
  small : ∀ j, 2*|val j| ≤ 2^j
  branch : ∀ j, 2 ≤ j → val j%4=1
  solves : ∀ j, 2 ≤ j → (2:ℤ)^(j+1) ∣ 3*val j^2-u

theorem exists_root {u : ℤ} (hu : 8 ∣ u-3) : Nonempty (Root u) := by
  choose r hr hs using lift hu
  let w := fun j => center (r j) (2^j)
  have small (j : ℕ) : 2*|w j| ≤ 2^j :=
    (center_spec _ (pow_pos (by decide : (0:ℤ)<2) _)).1
  have e (j : ℕ) : w j ≡ r j [ZMOD (2:ℤ)^j] :=
    (center_spec _ (pow_pos (by decide : (0:ℤ)<2) _)).2
  have branch (j : ℕ) (hj : 2 ≤ j) : w j%4=1 := by
    have h : w j ≡ r j [ZMOD 4] := (e j).of_dvd (pow_dvd_pow (2:ℤ) hj)
    exact Eq.trans h (hr j)
  have solves (j : ℕ) (hj : 2 ≤ j) : (2:ℤ)^(j+1) ∣ 3*w j^2-u := by
    have h2 := branch j hj
    have h3 := hr j
    have d : (2:ℤ)^(j+1) ∣ (r j-w j)*(r j+w j) := by
      rw [pow_succ]
      exact mul_dvd_mul (e j).dvd (by omega)
    obtain ⟨x,hx⟩ := d
    obtain ⟨y,hy⟩ := hs j
    exact ⟨y-3*x,by linear_combination hy-3*hx⟩
  have stable (j : ℕ) : (2:ℤ)^j ∣ w (j+1)-w j := by
    have h : r j ≡ r (j+1) [ZMOD (2:ℤ)^j] := by
      have ha := hr j
      have hb := hr (j+1)
      by_cases hj : j<2
      · apply Int.modEq_iff_dvd.mpr
        exact (pow_dvd_pow (2:ℤ) (show j ≤ 2 by omega)).trans (show (4:ℤ)∣r (j+1)-r j by omega)
      have d : (2:ℤ)^(j+1) ∣ 3*(r (j+1)^2-r j^2) := by
        have hh := dvd_sub ((pow_dvd_pow (2:ℤ) (Nat.le_succ (j+1))).trans (hs (j+1))) (hs j)
        simpa [mul_sub] using hh
      have ds := Int.prime_two.pow_dvd_of_dvd_mul_left (j+1) (by decide : ¬(2:ℤ)∣3) d
      rcases Exchange.roots (by omega) (by omega) ds with s|s
      · exact Int.modEq_iff_dvd.mpr s
      · have : (4:ℤ)∣r (j+1)+r j := (pow_dvd_pow (2:ℤ) (show 2 ≤ j by omega)).trans s
        omega
    exact ((e j).trans (h.trans ((e (j+1)).symm.of_dvd (pow_dvd_pow _ (Nat.le_succ _))))).dvd
  exact ⟨⟨⟨w,fun j => by
    have h := small j
    have hp := pow_pos (by decide : (0:ℤ)<2) j
    omega, stable⟩, small,branch,solves⟩⟩

def combine (a b : ℤ) (x : Short) : Short where
  val j := cut (a+b*x.val j) j
  bound j := (truncate _).bound j
  stable j := by
    have e : x.val j ≡ x.val (j+1) [ZMOD (2:ℤ)^j] := Int.modEq_iff_dvd.mpr (x.stable j)
    exact ((cut_eq _ j).trans (((e.mul_left b).add_left a).trans
      ((cut_eq _ (j+1)).symm.of_dvd (pow_dvd_pow _ (Nat.le_succ _))))).dvd

#print axioms exists_root
end Branch
end ThreeCubesResearch.XS
