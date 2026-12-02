import PairSumFibers
import PrimeDenominatorClasses

/-! Prime pair sums in the image of the binary norm of a pure cubic field.
The last condition on the fixed fiber is an integer square on an explicit
one-parameter affine lattice of algebraic integers. -/

namespace ThreeCubesResearch.PairSumNorm
open PrimeDenominatorForms PrimeDenominatorClasses PairSumFibers Polynomial

def norm (n u v w : ℤ) := u^3+n*v^3+n^2*w^3-3*n*u*v*w

private theorem binary_irred {n : ℤ} (hn : ∀ q : ℚ, q^3≠n) :
    Irreducible (polynomial 1 0 0 n) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (polynomial 1 0 0 n).natDegree=3 := by unfold polynomial; compute_degree!
    rw [h]; decide
  intro z hz
  apply hn (-z)
  simp [IsRoot,polynomial] at hz
  linear_combination -hz

/-- Subject to translated binary-cubic prime values, the prime can always
be chosen to be the norm of a+b∛n in specified classes a=-1, b=0 modulo M. -/
theorem principal_fibers (analytic : TranslatedPrimeValues) {n : ℤ}
    (hn : ¬(n≡4 [ZMOD 9] ∨ n≡5 [ZMOD 9])) (nc : ∀ q : ℚ, q^3≠n)
    (M bound : ℕ) (hm : M≠0) :
    ∃ (p : ℕ) (s : Bool) (a b : ℤ), p.Prime ∧ bound<p ∧ p%27=26 ∧
      p=a^3+n*b^3 ∧ a ≡ -1 [ZMOD (M:ℤ)] ∧ b ≡ 0 [ZMOD (M:ℤ)] ∧
      ∀ (q : ℕ) [Fact q.Prime], ∃ X Z : ℤ_[q], X^3+(((signed s p:ℤ):ℤ_[q])-X)^3+Z^3=n := by
  obtain ⟨s,works⟩ := signed_progression n hn
  obtain ⟨p,x,y,hp,large,eqn⟩ :=
    analytic 1 0 0 n one_ne_zero isCoprime_one_left (binary_irred nc) (27*M) (-1) 0
      (Nat.mul_ne_zero (by decide) hm) (fun q hq => ⟨0,0,by
        simp [form]; exact fun h => hq.ne_one (Nat.dvd_one.mp (by exact_mod_cast h))⟩)
      (max (max bound n.natAbs) 5)
  let a := -1+27*(M:ℤ)*x
  let b := 27*(M:ℤ)*y
  have e : (p:ℤ)=a^3+n*b^3 := by simpa [form,a,b] using eqn.symm
  have eq27 : (p:ZMod 27)=(26:ℕ) := by
    have ee := congrArg (Int.castRingHom (ZMod 27)) e
    have zero : (27:ZMod 27)=0 := by decide
    have neg : (-1:ZMod 27)=26 := by decide
    simpa [a,b,zero,neg,show (26:ZMod 27)^3=26 by decide] using ee
  have p27 : p % 27=26 := (ZMod.natCast_eq_natCast_iff _ _ _).1 eq27
  refine ⟨p,s,a,b,hp,by omega,p27,e,?_,?_,works p hp (by omega) (by omega) p27⟩
  · apply Int.modEq_of_dvd
    exact ⟨-27*x,by dsimp [a]; ring⟩
  · apply Int.modEq_of_dvd
    exact ⟨-27*y,by dsimp [b]; ring⟩

private theorem cube_inj {p : ℕ} [Fact p.Prime] (hp : p%3=2) {x y : ZMod p}
    (he : x^3=y^3) : x=y := by
  have inv (a:ZMod p) : (a^3)^((2*p-1)/3)=a := by
    by_cases hz : a=0
    · have pos : (2*p-1)/3≠0 := by omega
      simp [hz,pos]
    rw [← pow_mul,show 3*((2*p-1)/3)=(p-1)*2+1 by omega,pow_succ,pow_mul,
      ZMod.pow_card_sub_one_eq_one hz]; ring
  rw [← inv x,he,inv]

/-- Multiplying the coordinates of the inverse by the norm produces integral
coordinates in the cubic order `ℤ[∛n]`. -/
def adjA (n a b c : ℤ) := a^2-n*b*c
def adjB (n a b c : ℤ) := n*c^2-a*b
def adjC (_n a b c : ℤ) := b^2-a*c

private theorem norm_quotient {n a b c p z u v w : ℤ} (hp : p≠0)
    (e : p=norm n a b c) (hu : p*u=z*adjA n a b c-n*adjC n a b c)
    (hv : p*v=z*adjB n a b c-adjA n a b c) (hw : p*w=z*adjC n a b c-adjB n a b c) :
    p*norm n u v w=z^3-n := by
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  calc
    p^2*(p*norm n u v w)=norm n (p*u) (p*v) (p*w) := by unfold norm; ring
    _=p^2*(z^3-n) := by rw [hu,hv,hw,e]; unfold norm adjA adjB adjC; ring

/-- A prime ternary norm gives the complete integer-square equation for its
pair-sum fiber. The four witnesses specify the unique cube-root class `r`
and the coordinates of `(r-∛n)/(a+b∛n+c∛n²)` in the cubic order. -/
theorem ternary_square_pencil {p : ℕ} (hp : p.Prime) (hp3 : p%3=2) (a b c n δ : ℤ)
    (hδ : δ^2=1) (e : (p:ℤ)=norm n a b c) :
    ∃ r u v w : ℤ, (r:ZMod p)^3=n ∧
      (p:ℤ)*u=r*adjA n a b c-n*adjC n a b c ∧ (p:ℤ)*v=r*adjB n a b c-adjA n a b c ∧
      (p:ℤ)*w=r*adjC n a b c-adjB n a b c ∧
      ((∃ x z : ℤ, x^3+(δ*(p:ℤ)-x)^3+z^3=n) ↔
        ∃ k h : ℤ, (p:ℤ)^2+3*h^2+4*δ*norm n
          (u+k*adjA n a b c) (v+k*adjB n a b c) (w+k*adjC n a b c)=0 ∧ 2∣δ*(p:ℤ)+h) := by
  let : Fact p.Prime := ⟨hp⟩
  let P : ℤ := p
  have pz : P≠0 := by dsimp [P]; exact_mod_cast hp.ne_zero
  let A := adjA n a b c
  let B := adjB n a b c
  let C := adjC n a b c
  let r : ℤ := ((n:ZMod p)^((2*p-1)/3)).val
  have root : (r:ZMod p)^3=n := by
    rw [show (r:ZMod p)=(n:ZMod p)^((2*p-1)/3) by simp [r],← pow_mul]
    by_cases h : (n:ZMod p)=0
    · simp [h,show (2*p-1)/3*3≠0 by omega]
    rw [show ((2*p-1)/3)*3=(p-1)*2+1 by omega,pow_succ,pow_mul,ZMod.pow_card_sub_one_eq_one h]; ring
  have hA : A^2-n*B*C=P*a := by change _=(p:ℤ)*a; rw [e]; dsimp [A,B,C,adjA,adjB,adjC,norm]; ring
  have hB : n*C^2-A*B=P*b := by change _=(p:ℤ)*b; rw [e]; dsimp [A,B,C,adjA,adjB,adjC,norm]; ring
  have hC : B^2-A*C=P*c := by change _=(p:ℤ)*c; rw [e]; dsimp [A,B,C,adjA,adjB,adjC,norm]; ring
  have ea := congrArg (Int.castRingHom (ZMod p)) hA
  have eb := congrArg (Int.castRingHom (ZMod p)) hB
  have ec := congrArg (Int.castRingHom (ZMod p)) hC
  simp [P] at ea eb ec
  have erc : (r:ZMod p)*C=B := by
    apply cube_inj hp3
    rw [mul_pow,root]
    linear_combination (C:ZMod p)*eb-(B:ZMod p)*ec
  have rems : (r:ZMod p)*A=(n:ZMod p)*C ∧ (r:ZMod p)*B=A := by
    by_cases cz : (C:ZMod p)=0
    · have bz : (B:ZMod p)=0 := by simpa [cz] using ec
      have az : (A:ZMod p)=0 := by simpa [cz] using ea
      simp [az,bz,cz]
    have rb : (r:ZMod p)*B=A := by
      apply mul_right_cancel₀ cz
      linear_combination (B:ZMod p)*erc+ec
    refine ⟨?_,rb⟩
    apply mul_right_cancel₀ cz
    linear_combination (A:ZMod p)*erc-eb
  obtain ⟨u,hu⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (r*A-n*C) p).1 (by push_cast; rw [rems.1]; ring)
  obtain ⟨v,hv⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (r*B-A) p).1 (by push_cast; rw [rems.2]; ring)
  obtain ⟨w,hw⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (r*C-B) p).1 (by push_cast; rw [erc]; ring)
  have eqk (k : ℤ) : P*norm n (u+k*A) (v+k*B) (w+k*C)=(r+P*k)^3-n := by
    apply norm_quotient pz e
    · change P*(u+k*A)=(r+P*k)*A-n*C; linear_combination -hu
    · change P*(v+k*B)=(r+P*k)*B-A; linear_combination -hv
    · change P*(w+k*C)=(r+P*k)*C-B; linear_combination -hw
  refine ⟨r,u,v,w,root,hu.symm,hv.symm,hw.symm,?_⟩
  constructor
  · rintro ⟨x,z,he⟩
    have ze : (z:ZMod p)^3=n := by
      have h := congrArg (Int.castRingHom (ZMod p)) he
      simp at h; linear_combination h
    have zr : (z:ZMod p)=r := cube_inj hp3 (ze.trans root.symm)
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z-r) p).1 (by push_cast; rw [zr]; ring)
    have zk : z=r+P*k := by change z-r=P*k at hk; omega
    let h := 2*x-δ*P
    refine ⟨k,h,?_,⟨x,by dsimp [h,P]; ring⟩⟩
    apply mul_left_cancel₀ pz
    rw [mul_zero]
    rw [zk] at he
    change x^3+(δ*P-x)^3+(r+P*k)^3=n at he
    change P*(P^2+3*(2*x-δ*P)^2+4*δ*norm n _ _ _)=0
    rcases sq_eq_one_iff.mp hδ with rfl|rfl
    · linear_combination 4*(eqk k)+4*he
    · linear_combination -4*(eqk k)-4*he
  · rintro ⟨k,h,square,⟨x,hx⟩⟩
    refine ⟨x,r+P*k,?_⟩
    change δ*P+h=2*x at hx
    have hh : h=2*x-δ*P := by omega
    rw [hh] at square
    change P^2+3*(2*x-δ*P)^2+4*δ*norm n _ _ _=0 at square
    change x^3+(δ*P-x)^3+(r+P*k)^3=n
    suffices eq4 : 4*(x^3+(δ*P-x)^3+(r+P*k)^3-n)=0 by linarith only [eq4]
    rcases sq_eq_one_iff.mp hδ with rfl|rfl
    · linear_combination P*square-4*(eqk k)
    · linear_combination -P*square-4*(eqk k)

/-- Specializing to the binary norm produces a translation direction
`(a²,-ab,b²)`. -/
theorem square_pencil {p : ℕ} (hp : p.Prime) (hp3 : p%3=2) (a b n δ : ℤ)
    (hδ : δ^2=1) (e : (p:ℤ)=a^3+n*b^3) :
    ∃ r u v w : ℤ, (p:ℤ)*u=r*a^2-n*b^2 ∧ (p:ℤ)*v= -a*(r*b+a) ∧ (p:ℤ)*w=b*(r*b+a) ∧
      ((∃ x z : ℤ, x^3+(δ*(p:ℤ)-x)^3+z^3=n) ↔
        ∃ k h : ℤ, (p:ℤ)^2+3*h^2+4*δ*norm n (u+k*a^2) (v-k*a*b) (w+k*b^2)=0 ∧
          2∣δ*(p:ℤ)+h) := by
  obtain ⟨r,u,v,w,_,hu,hv,hw,h⟩ := ternary_square_pencil hp hp3 a b 0 n δ hδ (by simpa [norm] using e)
  simp only [adjA,adjB,adjC,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true,mul_zero,sub_zero,zero_sub] at hu hv hw h
  refine ⟨r,u,v,w,hu,?_,?_,?_⟩
  · linear_combination hv
  · linear_combination hw
  simpa only [show ∀ k : ℤ, k * -(a*b) = -(k*a*b) by intro k; ring,← sub_eq_add_neg] using h

end ThreeCubesResearch.PairSumNorm
