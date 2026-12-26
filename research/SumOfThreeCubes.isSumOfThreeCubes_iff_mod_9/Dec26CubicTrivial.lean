import Dec26TripleReciprocity
import Dec26InertSymbol

/-! A cube prime to the modulus contributes one at every prime, with
the factor at three depending on primitivity modulo the ramified prime. -/
namespace ThreeCubesResearch.CubicLocal
open QuadraticAlgebra EisensteinResidual CubicJacobi
variable {B : Eis} {q : ℕ}

theorem ramified_cube (hn : ¬3∣B.norm) : RamifiedSymbol.Ramified (B^3) 1 := by
  have h : (B^3).im=3*B.re*B.im*(B.re-B.im) := by
    simp [pow_succ,re_mul,im_mul]
    ring
  have test : ∀ a b : ZMod 3, a^2-a*b+b^2≠0 → a*b*(a-b)=0 := by decide +kernel
  have dv : (3:ℤ)∣B.re*B.im*(B.re-B.im) := by
    have he := mt (ZMod.intCast_zmod_eq_zero_iff_dvd B.norm 3).mp hn
    rw [norm_formula] at he
    push_cast at he
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    exact test _ _ he
  refine ⟨one_pow _,Int.modEq_iff_dvd.mpr ?_⟩
  obtain ⟨k,hk⟩ := dv
  exact ⟨-k,by rw [h];simp only [im_one,mul_zero];linear_combination -3*hk⟩

theorem split_cube [hq : Fact q.Prime] (s : q%3=1) (hn : ¬(q:ℤ)∣B.norm) :
    SplitSymbol.Split q (B^3) 1 := by
  refine ⟨one_pow _,?_⟩
  intro F _ _ f
  have nz := InertSymbol.nonzero f hn
  have nz' := mt (CharP.intCast_eq_zero_iff F q B.norm).mp hn
  have ft : (f root)^q = f root := by
    have e : (f root)^3=1 := by rw [←map_pow,primitive_root.pow_eq_one,map_one]
    rw [pow_eq_pow_mod _ e,s,pow_one]
  have fb : (f B)^q=f B := by
    rw [InertSymbol.image f,←frobenius_def,map_add,map_intCast,map_mul,map_intCast,
      frobenius_def,ft]
  have e : 3*((q-1)/3)=q-1 := by omega
  rw [map_one,one_mul,map_pow,map_pow,Int.cast_pow,←mul_pow,←pow_mul,e]
  apply mul_right_cancel₀ (mul_ne_zero nz' nz)
  rw [←pow_succ,Nat.sub_add_cancel hq.out.pos,one_mul,mul_pow,fb,←frobenius_def,map_intCast]

theorem cube (hp : q.Prime) (hn : ¬(q:ℤ)∣(B^3).norm) : Value q (B^3) 1 := by
  have hb : ¬(q:ℤ)∣B.norm := by
    intro h
    apply hn
    rw [map_pow]
    exact dvd_pow h (by decide)
  let : Fact q.Prime := ⟨hp⟩
  unfold Value
  split_ifs with h s
  · apply ramified_cube
    subst q
    simpa using hb
  · exact split_cube s hb
  · exact InertSymbol.cube (inert hp h s) hn

theorem cube_balanced {l : List ℕ} (r : Regular l (B^3)) : Balanced l (B^3) := by
  refine ⟨fun _ => 1,fun q hq => cube (r q hq).1 (r q hq).2,?_⟩
  simp

end ThreeCubesResearch.CubicLocal
