import Dec26AllLevels

/-! Two prescribed, opposite cubic characters on complementary
arguments in a prime field. A finite injection suffices. -/

namespace ThreeCubesResearch.CubicPatch
open EisensteinResidual CubicJacobi PrimeImage CubicPower TripleReciprocity

variable {p : ℕ} [hp : Fact p.Prime]

lemma complements_aux {K : Type*} [Field K] [Finite K] {h : ℕ} {w g : K}
    (hw : IsPrimitiveRoot w 3) (gh : g^h=w) (hn : h≠0)
    (cubic : ∀ x : K, x≠0 → (x^h)^3=1) :
    ∃ x : K, x^h=w ∧ (1-x)^h=w^2 := by
  classical
  let S := {x : K // x^h=w}
  have nz : w≠0 := (hw.isUnit (by decide)).ne_zero
  have nw := hw.ne_one (by decide)
  have n1 (x : S) : (x:K)≠1 := by
    intro e
    exact nw (by rw [←x.property,e,one_pow])
  have n0 (x : S) : (x:K)≠0 := by
    intro e
    exact nz (by rw [←x.property,e,zero_pow hn])
  have nb : w⁻¹≠w := by
    intro e
    have h2 : w*w=1 := by nth_rw 1 [←e]; exact inv_mul_cancel₀ nz
    apply nw
    calc
      w = (w*w)*w := by rw [h2,one_mul]
      _ = 1 := by rw [←sq,←pow_succ,hw.pow_eq_one]
  by_contra! bad
  let z : S → K := fun x => if (1-(x:K))^h=1 then (x:K) else (x:K)⁻¹
  have zi : Function.Injective z := by
    intro x y he
    apply Subtype.ext
    dsimp only [z] at he
    split_ifs at he
    · exact he
    · have eq := congrArg (fun z : K => z^h) he
      simp only [inv_pow,x.property,y.property] at eq
      exact (nb eq.symm).elim
    · have eq := congrArg (fun z : K => z^h) he
      simp only [inv_pow,x.property,y.property] at eq
      exact (nb eq).elim
    · exact inv_injective he
  have zc (x : S) : (1-z x)^h=1 := by
    dsimp only [z]
    split_ifs with hx
    · exact hx
    have h1 : (1-(x:K))^h=w := by
      obtain ⟨i,hi,e⟩ := hw.eq_pow_of_pow_eq_one (cubic _ (sub_ne_zero.mpr (n1 x).symm))
      interval_cases i
      · exact (hx ((pow_zero w).symm.trans e |>.symm)).elim
      · simpa using e.symm
      · exact (bad x x.property e.symm).elim
    have neg : (-1:K)^h=1 := by
      have hc := cubic (-1) (neg_ne_zero.mpr one_ne_zero)
      have h2 : ((-1:K)^h)^2=1 := by rw [←pow_mul,mul_comm,pow_mul];simp
      rw [show (3:ℕ)=2+1 from rfl,pow_succ,h2,one_mul] at hc
      exact hc
    rw [show 1-(x:K)⁻¹=(-1)*(1-(x:K))/(x:K) by have := n0 x;field_simp;ring,
      div_pow,mul_pow,neg,one_mul,h1,x.property,div_self nz]
  let F : S → S := fun x => ⟨g*(1-z x),by rw [mul_pow,gh,zc, mul_one]⟩
  have ng : g≠0 := by intro e; exact nz (by rw [←gh,e,zero_pow hn])
  have fi : Function.Injective F := by
    intro x y e
    have h : g*(1-z x)=g*(1-z y) := congrArg Subtype.val e
    exact zi (sub_right_inj.mp (mul_left_cancel₀ ng h))
  obtain ⟨x,hx⟩ := Finite.surjective_of_injective fi ⟨g,gh⟩
  have he : g*(1-z x)=g := congrArg Subtype.val hx
  have hz : z x=0 := by
    have e := mul_left_cancel₀ ng (he.trans (mul_one g).symm)
    exact sub_eq_self.mp e
  dsimp only [z] at hz
  split_ifs at hz
  · exact n0 x hz
  · exact inv_ne_zero (n0 x) hz

lemma cube_root {x : ZMod p} (sp : p%3=1) (hx : x^((p-1)/3)=1) :
    ∃ u : ZMod p, u^3=x := by
  have p2 := hp.out.two_le
  let : NeZero (p-1) := ⟨by omega⟩
  have pp : p-1=(p-1)/3*3 := by omega
  obtain ⟨g,hg⟩ := field_generator p
  have h : x^(p-1)=1 := by rw [pp,pow_mul,hx,one_pow]
  obtain ⟨i,_,hi⟩ := hg.eq_pow_of_pow_eq_one h
  rw [←hi,←pow_mul,mul_comm,pow_mul] at hx
  have d := (hg.pow (by omega) pp).dvd_of_pow_eq_one i hx
  obtain ⟨k,hk⟩ := d
  exact ⟨g^k,by rw [←pow_mul,mul_comm k,←hk,hi]⟩

theorem complements (sp : p%3=1) (c : ZMod p) :
    ∃ x u : ZMod p, x≠0 ∧ 1-x≠0 ∧ u^3=x*(1-x) ∧ c*x^((p-1)/3)≠1 := by
  have p2 := hp.out.two_le
  let h := (p-1)/3
  have hn : h≠0 := by unfold h;omega
  have pp : p-1=h*3 := by unfold h;omega
  let : NeZero (p-1) := ⟨by omega⟩
  obtain ⟨g,hg⟩ := field_generator p
  let w := g^h
  have hw : IsPrimitiveRoot w 3 := hg.pow (by omega) pp
  have nw := (hw.isUnit (by decide)).ne_zero
  obtain ⟨x,hx,hy⟩ := complements_aux hw (g:=g) (h:=h) rfl hn
    (fun a ha => by rw [←pow_mul,←pp,ZMod.pow_card_sub_one_eq_one ha])
  have nx : x≠0 := by intro e;exact nw (by rw [←hx,e,zero_pow hn])
  have ny : 1-x≠0 := by
    intro e
    exact pow_ne_zero 2 nw (by rw [←hy,e,zero_pow hn])
  have e : (x*(1-x))^h=1 := by rw [mul_pow,hx,hy,←pow_succ',hw.pow_eq_one]
  obtain ⟨u,hu⟩ := cube_root sp e
  by_cases hc : c*x^h=1
  · refine ⟨1-x,u,ny,by simpa using nx,by rw [sub_sub_cancel,mul_comm,hu],?_⟩
    change c*(1-x)^h≠1
    rw [hy,sq,←mul_assoc,←hx,hc,one_mul,hx]
    exact hw.ne_one (by decide)
  · exact ⟨x,u,nx,ny,hu,hc⟩

#print axioms complements

end ThreeCubesResearch.CubicPatch
