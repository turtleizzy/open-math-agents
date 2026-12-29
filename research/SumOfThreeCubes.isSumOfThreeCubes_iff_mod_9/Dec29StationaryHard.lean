import Dec29StationaryFrame

/-! Short representatives modulo powers of three in every translated box for both signed classes of valuation one. -/
namespace ThreeCubesResearch.Stationary

variable {m n : ℤ} {j : ℕ}

lemma shape (hm : UnitOne m) :
    ∃ c U : ℤ, UnitOne c ∧ UnitOne U ∧ 3*U=2+c^3 ∧
      0 < U ∧ |c| ≤ 7 ∧ (9:ℤ) ∣ m-U := by
  unfold UnitOne at hm ⊢
  by_cases h1 : (9:ℤ) ∣ m-1
  · exact ⟨1,1,by decide,by decide,by decide,by decide,by decide,h1⟩
  by_cases h2 : (9:ℤ) ∣ m-22
  · exact ⟨4,22,by decide,by decide,by decide,by decide,by decide,h2⟩
  exact ⟨7,115,by decide,by decide,by decide,by decide,by decide,by omega⟩

theorem hard_pos (hn : (9:ℤ) ∣ n-3) (hj : 0 < j) (X Y Z : ℤ) :
    ∃ x y z w : ℤ, n = x^3+y^3+z^3+3^(j*7+1)*w ∧ UnitOne w ∧
      |x-X| ≤ 177*3^(j*4) ∧ |y-Y| ≤ 177*3^(j*4) ∧ |z-Z| ≤ 177*3^(j*4) := by
  obtain ⟨m,hm,rfl⟩ : ∃ m : ℤ, UnitOne m ∧ n=3*m := by
    obtain ⟨l,hl⟩ := hn
    exact ⟨1+3*l,⟨l,by ring⟩,by omega⟩
  obtain ⟨c,U,hc,hu,e,up,cb,hm'⟩ := shape hm
  have hd : 0 < 6*U := by omega
  have cb2 : |c^2| ≤ 49 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    rw [abs_le] at cb
    nlinarith
  let R := 2*(X+Y+c^2*Z)
  let T := 3*U*(X-Y)
  let V := c*(X+Y)-2*Z
  obtain ⟨r,t,v,q,h,_,ht,hv,hR,hT,hV⟩ := three_lifts hu hc hm' hd R T V j hj
  have hp : (3:ℤ) ∣ 3^j := dvd_pow_self _ hj.ne'
  obtain ⟨w,hw,hw'⟩ := expand e hp hc ht hv h
  rw [pow_succ (3:ℤ) (j*7),pow_mul,mul_comm _ (3:ℤ),pow_mul]
  refine ⟨_,_,_,w,hw,hw',?_,?_,?_⟩
  · refine transport hd hR hT hV (a:=1) (b:=1) (e:=c^2)
      (by decide) (by decide) cb2 ?_ (by ring)
    unfold R T V
    linear_combination (X+Y)*e
  · refine transport hd hR hT hV (a:=1) (b:=-1) (e:=c^2)
      (by decide) (by decide) cb2 ?_ (by ring)
    unfold R T V
    linear_combination (X+Y)*e
  · refine transport hd hR hT hV (a:=c) (b:=0) (e:=-2)
      cb (by decide) (by decide) ?_ (by ring)
    unfold R T V
    linear_combination 2*Z*e

theorem hard (hn : n % 9 = 3 ∨ n % 9 = 6) (hj : 0 < j) (X Y Z : ℤ) :
    ∃ x y z w : ℤ, n = x^3+y^3+z^3+3^(j*7+1)*w ∧ ¬(3:ℤ) ∣ w ∧
      |x-X| ≤ 177*3^(j*4) ∧ |y-Y| ≤ 177*3^(j*4) ∧ |z-Z| ≤ 177*3^(j*4) := by
  rcases hn with h|h
  · obtain ⟨x,y,z,w,he,hw,hs⟩ := hard_pos (n:=n) (by omega) hj X Y Z
    unfold UnitOne at hw
    exact ⟨x,y,z,w,he,by omega,hs⟩
  obtain ⟨x,y,z,w,he,hw,hx,hy,hz⟩ := hard_pos (n:=-n) (by omega) hj (-X) (-Y) (-Z)
  unfold UnitOne at hw
  rw [abs_le] at hx hy hz
  exact ⟨-x,-y,-z,-w,by linear_combination -he,by omega,
    abs_le.mpr (by omega),abs_le.mpr (by omega),abs_le.mpr (by omega)⟩

#print axioms hard_pos
#print axioms hard

end ThreeCubesResearch.Stationary
