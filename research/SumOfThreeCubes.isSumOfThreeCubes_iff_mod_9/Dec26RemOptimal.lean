import Dec26RemDen
import Dec26RemPrimitive

/-! Integral quadratic and one third of an integral cubic, with the
denominator in the leading term sharp. -/
namespace ThreeCubesResearch.CuspRem
open Polynomial

private theorem thirds : (3:ℚ[X])*C (1/3:ℚ)=1 := by
  rw [show (3:ℚ[X])=C (3:ℚ) by simp [map_ofNat],←map_mul]
  norm_num

private theorem poly_cusp (N a b c e D : ℚ[X])
    (h : 3*D=Q N a b c X+e*(X^3-12*N)) :
    X^3-12*N ∣ 3*X*D^2+4*P N a b c X^3 := by
  refine ⟨C (1/3:ℚ)*(quartic N a b c e X-3),?_⟩
  apply mul_left_cancel₀ (show (3:ℚ[X])≠0 by norm_num)
  linear_combination quartic_eq N a b c e X+X*(3*D+(Q N a b c X+e*(X^3-12*N)))*h-
    (X^3-12*N)*(quartic N a b c e X-3)*thirds

theorem integral_polys {N s d z a b c e : ℤ}
    (hp : P N a b c s=z) (hq : Q N a b c s+e*(s^3-12*N)=3*d) :
    ∃ (D Z : ℚ[X]) (U V : ℤ[X]),
      Interpolates (12*(N:ℚ)) s d z D Z ∧
      U.map (Int.castRingHom ℚ)=3*D ∧ V.map (Int.castRingHom ℚ)=Z := by
  let f := Int.castRingHom ℚ
  let U : ℤ[X] := Q (C N) (C a) (C b) (C c) X+C e*(X^3-12*C N)
  let V : ℤ[X] := P (C N) (C a) (C b) (C c) X
  let D := C (1/3:ℚ)*U.map f
  let Z := V.map f
  have hh : 3*D=U.map f := by unfold D; rw [←mul_assoc,thirds,one_mul]
  have hu : U.map f=Q (C (N:ℚ)) (C (a:ℚ)) (C (b:ℚ)) (C (c:ℚ)) X+
      C (e:ℚ)*(X^3-12*C (N:ℚ)) := by simp [f,U,Q,Polynomial.map_ofNat]
  have hv : Z=P (C (N:ℚ)) (C (a:ℚ)) (C (b:ℚ)) (C (c:ℚ)) X := by
    simp [Z,V,P,f,Polynomial.map_ofNat]
  refine ⟨D,Z,U,V,⟨?_,?_,?_,?_,?_⟩,hh.symm,rfl⟩
  · unfold D
    rw [hu]
    unfold Q
    compute_degree!
  · rw [hv]
    unfold P
    compute_degree!
  · rw [hv,show C (12*(N:ℚ))=12*C (N:ℚ) by simp [map_ofNat]]
    exact poly_cusp _ _ _ _ _ _ (hh.trans hu)
  · have hu' : (U.map f).eval (s:ℚ)=3*d := by
      rw [hu]
      unfold Q at hq ⊢
      simp only [eval_add,eval_sub,eval_X,eval_C,eval_mul,eval_pow,eval_ofNat]
      simpa only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_pow,
        Int.cast_ofNat] using congrArg (Int.cast : ℤ → ℚ) hq
    unfold D
    rw [eval_mul,eval_C,hu']
    ring
  · rw [hv]
    unfold P at hp ⊢
    simp only [eval_sub,eval_neg,eval_add,eval_X,eval_C,eval_mul,eval_pow,eval_ofNat]
    simpa only [Int.cast_mul,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_pow,
        Int.cast_ofNat] using congrArg (Int.cast : ℤ → ℚ) hp

theorem optimal {n x y z : ℤ} (h : 3∣n) (hh : ¬9∣n)
    (he : n=x^3+y^3+z^3) (hc : IsCoprime ((x+y)^3-4*n) (2*z)) :
    ∃ (D Z : ℚ[X]) (U V : ℤ[X]),
      Interpolates (4*(n:ℚ)) ((x+y:ℤ):ℚ) ((x-y:ℤ):ℚ) z D Z ∧
      U.map (Int.castRingHom ℚ)=3*D ∧ V.map (Int.castRingHom ℚ)=Z ∧
      (D.coeff 3).den=3 := by
  obtain ⟨N,hN⟩ := h
  have hn : (3:ℤ)∣n := ⟨N,hN⟩
  have hu : 3*N=x^3+y^3+z^3 := hN.symm.trans he
  obtain ⟨a,b,c,e,_,hp,hq,_⟩ := make rfl hu (show (x+y)^3-4*n=(x+y)^3-12*N
    by rw [hN];ring) hc
  rw [show (x+y)^3-4*n=(x+y)^3-12*N by rw [hN];ring] at hq
  obtain ⟨D,Z,U,V,hi,hU,hV⟩ := integral_polys hp hq
  rw [show (12:ℚ)*N=4*n by rw [hN]; push_cast; ring] at hi
  refine ⟨D,Z,U,V,hi,hU,hV,?_⟩
  have hden := denominator hn hh he hi
  have hco := congrArg (fun t : ℚ[X] => t.coeff 3) hU
  rw [coeff_map,show (3:ℚ[X])=C (3:ℚ) by simp [map_ofNat],coeff_C_mul] at hco
  have hd : Rat.divInt (U.coeff 3) 3=D.coeff 3 := by
    rw [Rat.divInt_eq_div,div_eq_iff (by norm_num : ((3:ℤ):ℚ)≠0)]
    simpa [mul_comm] using hco
  have dv := Rat.den_dvd (U.coeff 3) 3
  rw [hd] at dv
  exact Nat.dvd_antisymm (by exact_mod_cast dv) hden

#print axioms integral_polys
#print axioms optimal

end ThreeCubesResearch.CuspRem
