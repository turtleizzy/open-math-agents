import Dec30SecAvoid

/-! Arbitrarily large levels in each admissible progression with triples outside all rotated secants. -/
namespace ThreeCubesResearch.SecantMap

set_option maxHeartbeats 760000
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

theorem excluded_class (n : ℤ) (ha : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) :
    ∃ r s t : F, (∀ m : ℕ, 0< m → ∃ x y u : ℤ,
      (x:F)=r ∧ (y:F)=s ∧ (u:F)=t ∧ n≡x^3+y^3+u^3 [ZMOD (m:ℤ)]) ∧
    ∀ x y u : ℤ, (x:F)=r → (y:F)=s → (u:F)=t →
      x^3+y^3+u^3≠0 → Six (Miss (x^3+y^3+u^3)) x y u := by
  obtain ⟨r,s,t,hr,hn,he⟩ := supply (n:F)
  refine ⟨r,s,t,congruences ha hr hn,?_⟩
  intro x y u hx hy hu h
  apply exclude_six h
  push_cast
  rw [hx,hy,hu,hn]
  exact he

theorem large (n : ℤ) (ha : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9]))
    (m : ℕ) (hm : 0< m) (H : ℤ) :
    ∃ x y u N : ℤ, H< N ∧ 0< N ∧ n≡N [ZMOD (m:ℤ)] ∧
      x^3+y^3+u^3=N ∧ Six (Miss N) x y u := by
  obtain ⟨r,s,t,hc,he⟩ := excluded_class n ha
  obtain ⟨x,y,u,hx,hy,hu,hn⟩ := hc m hm
  let T := |H| +|x| +|y^3| +|u^3| +1
  let X := x+17*(m:ℤ)*T
  have ht : 0< T := by unfold T; positivity
  have hX : |H| +|y^3| +|u^3| < X := by
    have hh : T≤17*(m:ℤ)*T := le_mul_of_one_le_left ht.le (by omega)
    unfold X
    unfold T at hh
    linarith [neg_le_abs x]
  have hp : 1≤ X := by
    have h : 0≤ |H| +|y^3| +|u^3| := by positivity
    omega
  have hx3 : X≤ X^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp) (show 0≤ X^2+X by nlinarith)]
  have hN : |H| < X^3+y^3+u^3 := by linarith [neg_le_abs (y^3),neg_le_abs (u^3)]
  have h0 := (abs_nonneg H).trans_lt hN
  have hmod : x≡X [ZMOD (m:ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨17*T,by unfold X;ring⟩
  have hF : (X:F)=r := by
    unfold X
    push_cast
    rw [show (17:F)=0 by decide +kernel,zero_mul,zero_mul,add_zero,hx]
  exact ⟨X,y,u,_,(le_abs_self H).trans_lt hN,h0,
    hn.trans (((hmod.pow 3).add (Int.ModEq.refl _)).add (Int.ModEq.refl _)),rfl,
    he X y u hF hy hu h0.ne'⟩

#print axioms excluded_class
#print axioms large

end ThreeCubesResearch.SecantMap
