import Dec30IXBridge

/-! A simultaneous bound on the multiplier and its integer lift. -/
namespace ThreeCubesResearch.IX.Bridge

set_option maxHeartbeats 1100000

variable {B P Q a S T H X Y d A V d' A' V' G K : ℤ}

theorem tri {u w z v r : ℤ}
    (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (ux : |u| ≤ X) (wx : |w| ≤ X) (zx : |z| ≤ X)
    (vy : |v| ≤ Y) (ry : |r| ≤ Y) :
    |P*u*v-a*w*r-Q*z*r| ≤ (P+|a|+Q)*X*Y := by
  have hx := le_trans (abs_nonneg _) ux
  have t : ∀ n b c : ℤ, |b| ≤ X → |c| ≤ Y →
      |n*b*c| ≤ |n| *X*Y := by
    intro n b c hb hc
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hb (abs_nonneg _)) hc (abs_nonneg _)
      (mul_nonneg (abs_nonneg _) hx)
  calc
    _ ≤ |P*u*v|+|a*w*r|+|Q*z*r| := (abs_sub ..).trans (by gcongr; exact abs_sub ..)
    _ ≤ |P| *X*Y+|a| *X*Y+|Q| *X*Y :=
        add_le_add (add_le_add (t _ _ _ ux vy) (t _ _ _ wx ry)) (t _ _ _ zx ry)
    _ = _ := by rw [abs_of_nonneg hp,abs_of_nonneg hq];ring

/-- A disagreement at these scales produces a short nonzero
multiplier, with the same cost bound for both coordinates. -/
theorem change (h : Pair B P Q a S T d A V d' A' V')
    (bp : 0 < B) (pp : 0 < P) (qp : 0 < Q) (hp : 0 < H)
    (shared : d*A' = P*d'*A)
    (hd : |H*d| ≤ X) (ha : |A| ≤ X) (hv : |V| ≤ X)
    (hd' : |P*H*d'| ≤ Y) (ha' : |A'| ≤ Y) (hv' : |V'| ≤ Y)
    (diff : d*V' ≠ a*d'*A+Q*d'*V) :
    ∃ g k : ℤ, 0 < g ∧ B ∣ k-g*S ∧
      B*P*Q*max (H*g) |k| ≤ (P+|a|+Q)*X*Y := by
  obtain ⟨g,k,gm,eqg,eqk⟩ := combine h shared
  have hn : g ≠ 0 := by
    intro t
    rw [t,mul_zero] at eqg
    have e := (mul_eq_zero.mp eqg.symm).resolve_left pp.ne'
    apply diff
    linear_combination e
  have bq : 0 < B*P*Q := by positivity
  have eg : B*P*Q*(H*|g|) ≤ (P+|a|+Q)*X*Y := by
    have m := tri (a:=a) pp.le qp.le hd ha hv hv' hd'
    rw [show P*(H*d)*V'-a*A*(P*H*d')-Q*V*(P*H*d') = B*P*Q*(H*g) by
      linear_combination -H*eqg,abs_mul,abs_mul H g,
      abs_of_pos bq,abs_of_pos hp] at m
    exact m
  have ek : B*P*Q*|k| ≤ (P+|a|+Q)*X*Y := by
    have m := tri (a:=a) pp.le qp.le ha ha hv hv' ha'
    rw [show Q*V*A'=Q*A'*V by ring,← eqk,abs_mul,abs_of_pos bq] at m
    exact m
  have em : B*P*Q*max (H*|g|) |k| ≤ (P+|a|+Q)*X*Y := by
    rcases le_total (H*|g|) |k| with t|t
    · rwa [max_eq_right t]
    · rwa [max_eq_left t]
  rcases lt_or_gt_of_ne hn with hg|hg
  · refine ⟨-g,-k,neg_pos.mpr hg,?_,?_⟩
    · rw [show -k- -g*S=-(k-g*S) by ring]
      exact dvd_neg.mpr gm
    · rw [abs_neg, ← abs_of_neg hg]
      exact em
  · exact ⟨g,k,hg,gm,by rw [abs_of_pos hg] at em; exact em⟩

#print axioms tri
#print axioms change

end ThreeCubesResearch.IX.Bridge
