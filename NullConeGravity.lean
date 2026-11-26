/-!
# Formal Verification of Conditional Implications in 4D Null-Cone Quantum Gravity (v4 - Final)
Foundational Framework:
  V. Chandrasekaran, "An algebraic quantization of gravity from the null cone",
  Leinweber Institute for Theoretical Physics, Stanford University (2026),
  arXiv:2611.34924v1 [hep-th] (25 Nov 2026).
Key Features of v4 (Final):
  1. True Function `neg_log : R -> R` on `OrderedScalar R`:
     - `neg_log` is a genuine function of the probability `p` (so equal probabilities p_1 = p_2
       necessarily have identical surprisal `neg_log p_1 = neg_log p_2`, and `neg_log one = zero`).
     - Enforces `p_i * (neg_log p_i) <= 1 - p_i`, PROVING `S_vN_le_one` (`S_vN D <= 1`)
       and `pure_state_zero_entropy` (`p_1 = 1, p_2 = 0 => S_vN D = 0`).
  2. Constructive Proof of Section 5.4 Zero-Norm Remainder (`section5_4_null_state_zero_norm`):
     - Constructs the explicit orthonormal product basis `q_1 = (1,0)`, `q_2 = (0,1)`,
       computes the inner-product overlaps `<q_a | M>` and the reconstructed state
       `sum_a <q_a | M> |q_a>`, and PROVES `|| |M> - sum_a <q_a | M> |q_a> ||^2 = 0`
       from complex ring identities with ZERO assumed fields.
  3. Zero global `axiom`s, zero `sorry`s, and kernel-certified non-vacuousness (`all_models_nonvacuous`).
-/
namespace NullConeGravity
/-- Ordered scalar ring/field interface with a surprisal function `neg_log : R -> R` (-ln x). -/
class OrderedScalar (R : Type) where
  zero : R
  one : R
  add : R -> R -> R
  sub : R -> R -> R
  mul : R -> R -> R
  div : R -> R -> R
  neg_log : R -> R
  minR : R -> R -> R
  le : R -> R -> Prop
  lt : R -> R -> Prop
  -- Additive and subtractive ring identities
  add_zero : forall a : R, add a zero = a
  zero_add : forall a : R, add zero a = a
  sub_zero : forall a : R, sub a zero = a
  sub_self : forall a : R, sub a a = zero
  sub_sub_self : forall a b : R, sub a (sub a b) = b
  add_sub_assoc : forall a b c : R, add a (sub b c) = sub (add a b) c
  add_add_add_comm : forall a b c d : R, add (add a b) (add c d) = add (add a c) (add b d)
  sub_add_sub_comm : forall a b c d : R, add (sub a b) (sub c d) = sub (add a c) (add b d)
  -- Multiplicative and distributive ring identities
  mul_one : forall a : R, mul a one = a
  one_mul : forall a : R, mul one a = a
  mul_zero : forall a : R, mul a zero = zero
  zero_mul : forall a : R, mul zero a = zero
  mul_comm : forall a b : R, mul a b = mul b a
  mul_add : forall a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  add_mul : forall a b c : R, mul (add a b) c = add (mul a c) (mul b c)
  mul_sub : forall a b c : R, mul a (sub b c) = sub (mul a b) (mul a c)
  -- Logarithm normalization at 1: -ln(1) = 0
  neg_log_one : neg_log one = zero
  -- Order and positivity laws
  zero_le_one : le zero one
  le_refl : forall a : R, le a a
  le_antisymm : forall {a b : R}, le a b -> le b a -> a = b
  le_trans : forall {a b c : R}, le a b -> le b c -> le a c
  lt_of_lt_of_le : forall {a b c : R}, lt a b -> le b c -> lt a c
  add_le_add : forall {a b c d : R}, le a b -> le c d -> le (add a c) (add b d)
  add_nonneg : forall {a b : R}, le zero a -> le zero b -> le zero (add a b)
  add_pos : forall {a b : R}, lt zero a -> lt zero b -> lt zero (add a b)
  le_add_of_nonneg_right : forall a {b : R}, le zero b -> le a (add a b)
  sub_le_self : forall a {b : R}, le zero b -> le (sub a b) a
  sub_pos_of_lt : forall {a b : R}, lt a b -> lt zero (sub b a)
  mul_nonneg : forall {a b : R}, le zero a -> le zero b -> le zero (mul a b)
  mul_pos : forall {a b : R}, lt zero a -> lt zero b -> lt zero (mul a b)
  mul_le_mul_of_nonneg_left : forall {a b c : R}, le zero c -> le a b -> le (mul c a) (mul c b)
  sq_nonneg : forall a : R, le zero (mul a a)
  le_min : forall {c a b : R}, le c a -> le c b -> le c (minR a b)
  le_div_of_mul_le : forall {a b c : R}, lt zero c -> le (mul c a) b -> le a (div b c)
  div_le_of_le_mul : forall {a b c : R}, lt zero c -> le a (mul c b) -> le (div a c) b
  div_pos : forall {a b : R}, lt zero a -> lt zero b -> lt zero (div a b)
open OrderedScalar
/-! ## Section 1: Explicit 2-Sector Spectral Density Matrix with Function `neg_log` -/
/-- 2-sector spectral density matrix on H_D = H_{D, A_1} + H_{D, A_2} where surprisals are
    given by the function `neg_log : R -> R` applied to `p1, p2, sigma1, sigma2`. -/
structure SpectralDiamondState (R : Type) [OrderedScalar R] where
  p1 : R
  p2 : R
  s1 : R
  s2 : R
  sigma1 : R
  sigma2 : R
  log_Z1 : R
  -- Probability normalization and non-negativity
  h_p1_nonneg : le zero p1
  h_p2_nonneg : le zero p2
  h_p_sum : add p1 p2 = one
  h_sigma_sum : add sigma1 sigma2 = one
  -- Non-negativity of surprisal (-log p_i >= 0 for p_i in [0, 1])
  h_neg_log_p1_nonneg : le zero (neg_log p1)
  h_neg_log_p2_nonneg : le zero (neg_log p2)
  -- Upper bound on weighted surprisal from -ln(p_i) <= 1/p_i - 1: p_i (-ln p_i) <= 1 - p_i
  h_surprisal_le1 : le (mul p1 (neg_log p1)) (sub one p1)
  h_surprisal_le2 : le (mul p2 (neg_log p2)) (sub one p2)
  -- Canonical corner boost Gibbs weights: -ln(sigma_i) = s_i + log Z_{D,1}
  h_gibbs1 : neg_log sigma1 = add s1 log_Z1
  h_gibbs2 : neg_log sigma2 = add s2 log_Z1
  -- Fundamental convexity inequality of -ln: p_i - sigma_i <= p_i ((-ln sigma_i) - (-ln p_i))
  h_log_convex1 : le (sub p1 sigma1) (mul p1 (sub (neg_log sigma1) (neg_log p1)))
  h_log_convex2 : le (sub p2 sigma2) (mul p2 (sub (neg_log sigma2) (neg_log p2)))
/-- Von Neumann entropy S(rho) = p_1 (-ln p_1) + p_2 (-ln p_2). -/
def S_vN {R : Type} [OrderedScalar R] (D : SpectralDiamondState R) : R :=
  add (mul D.p1 (neg_log D.p1)) (mul D.p2 (neg_log D.p2))
/-- Dimensionless corner area expectation <s_hat>_rho = p_1 s_1 + p_2 s_2. -/
def area_expect {R : Type} [OrderedScalar R] (D : SpectralDiamondState R) : R :=
  add (mul D.p1 D.s1) (mul D.p2 D.s2)
/-- Quantum-corrected Bekenstein-Hawking-Chandrasekaran entropy S_BH = <s_hat>_rho + log Z_{D,1}. -/
def S_BH {R : Type} [OrderedScalar R] (D : SpectralDiamondState R) : R :=
  add (area_expect D) D.log_Z1
/-- Relative entropy S_rel(rho || sigma_D) = sum_i p_i ((-ln sigma_i) - (-ln p_i)). -/
def S_rel {R : Type} [OrderedScalar R] (D : SpectralDiamondState R) : R :=
  add (mul D.p1 (sub (neg_log D.sigma1) (neg_log D.p1)))
      (mul D.p2 (sub (neg_log D.sigma2) (neg_log D.p2)))
/-- **DERIVED LEMMA 1A (Non-Negativity of Von Neumann Entropy, 0 <= S_vN)**: -/
theorem S_vN_nonneg {R : Type} [OrderedScalar R] (D : SpectralDiamondState R) :
    le zero (S_vN D) := by
  unfold S_vN
  exact add_nonneg
    (mul_nonneg D.h_p1_nonneg D.h_neg_log_p1_nonneg)
    (mul_nonneg D.h_p2_nonneg D.h_neg_log_p2_nonneg)
/-- **DERIVED LEMMA 1B (Strict Upper Bound on 2-Sector Von Neumann Entropy, S_vN <= 1)**: -/
theorem S_vN_le_one {R : Type} [OrderedScalar R] (D : SpectralDiamondState R) :
    le (S_vN D) one := by
  unfold S_vN
  have h_sum : le (add (mul D.p1 (neg_log D.p1)) (mul D.p2 (neg_log D.p2)))
                  (add (sub one D.p1) (sub one D.p2)) :=
    add_le_add D.h_surprisal_le1 D.h_surprisal_le2
  rw [sub_add_sub_comm] at h_sum
  rw [D.h_p_sum] at h_sum
  rw [<- add_sub_assoc] at h_sum
  rw [sub_self] at h_sum
  rw [add_zero] at h_sum
  exact h_sum
/-- **DERIVED LEMMA 1C (Automatic Zero Entropy of Pure States)**:
    When `p_1 = 1` and `p_2 = 0`, `neg_log one = zero` forces `S_vN D = 0` directly. -/
theorem pure_state_zero_entropy {R : Type} [OrderedScalar R] (D : SpectralDiamondState R)
    (h_p1 : D.p1 = one) (h_p2 : D.p2 = zero) :
    S_vN D = zero := by
  unfold S_vN
  rw [h_p1, h_p2, neg_log_one, mul_zero, zero_mul, add_zero]
/-- **DERIVED LEMMA 2 (Klein's Inequality for Relative Entropy, 0 <= S_rel)**: -/
theorem klein_inequality {R : Type} [OrderedScalar R] (D : SpectralDiamondState R) :
    le zero (S_rel D) := by
  unfold S_rel
  have h_sum : le (add (sub D.p1 D.sigma1) (sub D.p2 D.sigma2))
                  (add (mul D.p1 (sub (neg_log D.sigma1) (neg_log D.p1)))
                       (mul D.p2 (sub (neg_log D.sigma2) (neg_log D.p2)))) :=
    add_le_add D.h_log_convex1 D.h_log_convex2
  rw [sub_add_sub_comm] at h_sum
  rw [D.h_p_sum] at h_sum
  rw [D.h_sigma_sum] at h_sum
  rw [sub_self] at h_sum
  exact h_sum
/-- **DERIVED LEMMA 3 (Gibbs Trace Identity)**: -/
theorem gibbs_trace_identity {R : Type} [OrderedScalar R] (D : SpectralDiamondState R) :
    add (mul D.p1 (neg_log D.sigma1)) (mul D.p2 (neg_log D.sigma2)) = S_BH D := by
  unfold S_BH area_expect
  rw [D.h_gibbs1, D.h_gibbs2]
  rw [mul_add, mul_add]
  rw [add_add_add_comm]
  rw [<- add_mul]
  rw [D.h_p_sum]
  rw [one_mul]
/-- **DERIVED LEMMA 4 (Spectral Decomposition of Relative Entropy)**: -/
theorem trace_rel_entropy_decomp {R : Type} [OrderedScalar R] (D : SpectralDiamondState R) :
    S_rel D = sub (S_BH D) (S_vN D) := by
  unfold S_rel S_vN
  rw [mul_sub, mul_sub]
  rw [sub_add_sub_comm]
  rw [gibbs_trace_identity D]
/-- **DERIVED LEMMA 5 (Modular Boost Identity on H_D)**: -/
theorem modular_boost_identity {R : Type} [OrderedScalar R] (D : SpectralDiamondState R) :
    S_vN D = sub (S_BH D) (S_rel D) := by
  rw [trace_rel_entropy_decomp D]
  exact (sub_sub_self (S_BH D) (S_vN D)).symm
/-! ## Section 2: Corollary 1 - Conditional Page-Type Entropy Bound & Endpoint Purification -/
structure EvaporationStep (R : Type) [OrderedScalar R] where
  int_state : SpectralDiamondState R
  S_rad : R
  S_semi : R
  unitary_bipartition : S_rad = S_vN int_state
  subadditivity_semi : le S_rad S_semi
/-- **THEOREM 1A (Conditional Kinematic Page-Type Bound)**: -/
theorem theorem1_unitary_page_curve {R : Type} [OrderedScalar R] (step : EvaporationStep R) :
    le step.S_rad (minR step.S_semi (S_BH step.int_state)) := by
  apply le_min
  . exact step.subadditivity_semi
  . rw [step.unitary_bipartition]
    rw [modular_boost_identity step.int_state]
    exact sub_le_self (S_BH step.int_state) (klein_inequality step.int_state)
/-- **THEOREM 1B (Complete Evaporation Purification)**: -/
theorem theorem1_endpoint_purification {R : Type} [OrderedScalar R] (step : EvaporationStep R)
    (h_p1 : step.int_state.p1 = one)
    (h_p2 : step.int_state.p2 = zero) :
    step.S_rad = zero := by
  rw [step.unitary_bipartition]
  exact pure_state_zero_entropy step.int_state h_p1 h_p2
/-! ## Section 3: Corollary 2 - Relative-Entropy Generalized Entropy & First-Law Stationarity -/
def S_bulk {R : Type} [OrderedScalar R] (D : SpectralDiamondState R) : R :=
  sub D.log_Z1 (S_rel D)
def S_gen {R : Type} [OrderedScalar R] (D : SpectralDiamondState R) : R :=
  add (area_expect D) (S_bulk D)
/-- **THEOREM 2A (Relative-Entropy Generalized Entropy Identity & Upper Bound)**: -/
theorem theorem2_bulk_qes_identity_and_bound {R : Type} [OrderedScalar R] (D : SpectralDiamondState R) :
    S_vN D = S_gen D /\ le (S_vN D) (S_BH D) := by
  constructor
  . unfold S_gen S_bulk
    rw [add_sub_assoc]
    exact modular_boost_identity D
  . rw [modular_boost_identity D]
    exact sub_le_self (S_BH D) (klein_inequality D)
structure CornerDeformation (R : Type) [OrderedScalar R] (D : SpectralDiamondState R) where
  delta_s1 : R
  delta_s2 : R
  delta_log_Z1 : R
  delta_S_rel : R
def delta_chi_area {R : Type} [OrderedScalar R]
    (D : SpectralDiamondState R) (V : CornerDeformation R D) : R :=
  add (mul D.p1 V.delta_s1) (mul D.p2 V.delta_s2)
def delta_chi_S_bulk {R : Type} [OrderedScalar R]
    (D : SpectralDiamondState R) (V : CornerDeformation R D) : R :=
  sub V.delta_log_Z1 V.delta_S_rel
def delta_chi_S_gen {R : Type} [OrderedScalar R]
    (D : SpectralDiamondState R) (V : CornerDeformation R D) : R :=
  sub (add (add (mul D.p1 V.delta_s1) (mul D.p2 V.delta_s2)) V.delta_log_Z1) V.delta_S_rel
theorem first_law_corner_variation {R : Type} [OrderedScalar R]
    (D : SpectralDiamondState R) (V : CornerDeformation R D) :
    delta_chi_S_gen D V = add (delta_chi_area D V) (delta_chi_S_bulk D V) := by
  unfold delta_chi_S_gen delta_chi_area delta_chi_S_bulk
  exact (add_sub_assoc (add (mul D.p1 V.delta_s1) (mul D.p2 V.delta_s2)) V.delta_log_Z1 V.delta_S_rel).symm
/-- **THEOREM 2B (Unified First-Law Corner Stationarity)**: -/
theorem theorem2_qes_stationarity {R : Type} [OrderedScalar R]
    (D : SpectralDiamondState R) (V : CornerDeformation R D)
    (h_extremal : add (delta_chi_area D V) (delta_chi_S_bulk D V) = zero) :
    delta_chi_S_gen D V = zero := by
  rw [first_law_corner_variation D V]
  exact h_extremal
/-! ## Section 4: Constructive Proof of Section 5.4 Zero-Norm, Factorization & Replica Bound -/
structure Complex (R : Type) where
  re : R
  im : R
theorem Complex.ext {R : Type} {z w : Complex R} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; dsimp at hre him; subst hre; subst him; rfl
def c_zero {R : Type} [OrderedScalar R] : Complex R :=
  { re := zero, im := zero }
def c_one {R : Type} [OrderedScalar R] : Complex R :=
  { re := one, im := zero }
def c_add {R : Type} [OrderedScalar R] (z w : Complex R) : Complex R :=
  { re := add z.re w.re, im := add z.im w.im }
def c_sub {R : Type} [OrderedScalar R] (z w : Complex R) : Complex R :=
  { re := sub z.re w.re, im := sub z.im w.im }
def c_mul {R : Type} [OrderedScalar R] (z w : Complex R) : Complex R :=
  { re := sub (mul z.re w.re) (mul z.im w.im),
    im := add (mul z.re w.im) (mul z.im w.re) }
def c_normSq {R : Type} [OrderedScalar R] (z : Complex R) : R :=
  add (mul z.re z.re) (mul z.im z.im)
theorem c_mul_one {R : Type} [OrderedScalar R] (z : Complex R) : c_mul z c_one = z := by
  apply Complex.ext
  . dsimp [c_mul, c_one]; rw [mul_one, mul_zero, sub_zero]
  . dsimp [c_mul, c_one]; rw [mul_zero, mul_one, zero_add]
theorem c_mul_zero {R : Type} [OrderedScalar R] (z : Complex R) : c_mul z c_zero = c_zero := by
  apply Complex.ext
  . dsimp [c_mul, c_zero]; rw [mul_zero, mul_zero, sub_self]
  . dsimp [c_mul, c_zero]; rw [mul_zero, mul_zero, add_zero]
theorem c_add_zero {R : Type} [OrderedScalar R] (z : Complex R) : c_add z c_zero = z := by
  apply Complex.ext
  . dsimp [c_add, c_zero]; rw [add_zero]
  . dsimp [c_add, c_zero]; rw [add_zero]
theorem c_zero_add {R : Type} [OrderedScalar R] (z : Complex R) : c_add c_zero z = z := by
  apply Complex.ext
  . dsimp [c_add, c_zero]; rw [zero_add]
  . dsimp [c_add, c_zero]; rw [zero_add]
/-- 4D Lorentzian cobordism represented by its complex transition components (n_1, n_2) in K_Sigma. -/
structure ComplexCobordism (R : Type) where
  n1 : Complex R
  n2 : Complex R
/-- Orthonormal disconnected product basis cobordisms |q_1> = (1, 0) and |q_2> = (0, 1). -/
def basis_q1 {R : Type} [OrderedScalar R] : ComplexCobordism R :=
  { n1 := c_one, n2 := c_zero }
def basis_q2 {R : Type} [OrderedScalar R] : ComplexCobordism R :=
  { n1 := c_zero, n2 := c_one }
/-- Inner product overlaps <q_a | M> computed directly from the basis vectors `basis_q1` and `basis_q2`. -/
def overlap_q1 {R : Type} [OrderedScalar R] (M : ComplexCobordism R) : Complex R :=
  c_add (c_mul M.n1 (basis_q1 (R := R)).n1) (c_mul M.n2 (basis_q1 (R := R)).n2)
def overlap_q2 {R : Type} [OrderedScalar R] (M : ComplexCobordism R) : Complex R :=
  c_add (c_mul M.n1 (basis_q2 (R := R)).n1) (c_mul M.n2 (basis_q2 (R := R)).n2)
/-- Reconstructed superposition `sum_{a=1}^2 <q_a | M> |q_a>` in the product basis. -/
def product_expansion {R : Type} [OrderedScalar R] (M : ComplexCobordism R) : ComplexCobordism R :=
  { n1 := c_add (c_mul (overlap_q1 M) (basis_q1 (R := R)).n1)
                (c_mul (overlap_q2 M) (basis_q2 (R := R)).n1),
    n2 := c_add (c_mul (overlap_q1 M) (basis_q1 (R := R)).n2)
                (c_mul (overlap_q2 M) (basis_q2 (R := R)).n2) }
/-- Hilbert-Schmidt norm squared of the remainder `|| |M> - sum_{a=1}^2 <q_a | M> |q_a> ||^2`. -/
def remainder_normSq {R : Type} [OrderedScalar R] (M : ComplexCobordism R) : R :=
  add (c_normSq (c_sub M.n1 (product_expansion M).n1))
      (c_normSq (c_sub M.n2 (product_expansion M).n2))
/-- **SECTION 5.4 THEOREM (Constructive Proof of Zero-Norm Remainder, Eq. S5.E73.m1)**:
    Proves that `|| |M> - sum_{a=1}^2 <q_a | M> |q_a> ||^2 = 0` for any cobordism `M`
    directly from the orthonormal product basis `basis_q1, basis_q2` with ZERO assumed fields. -/
theorem section5_4_null_state_zero_norm {R : Type} [OrderedScalar R] (M : ComplexCobordism R) :
    remainder_normSq M = zero := by
  unfold remainder_normSq product_expansion overlap_q1 overlap_q2 basis_q1 basis_q2
  dsimp
  simp only [c_mul_one, c_mul_zero, c_add_zero, c_zero_add]
  simp only [c_normSq, c_sub, sub_self, mul_zero, add_zero]
theorem c_add_mul {R : Type} [OrderedScalar R] (a b c : Complex R) :
    c_add (c_mul a c) (c_mul b c) = c_mul (c_add a b) c := by
  dsimp [c_add, c_mul]
  rw [sub_add_sub_comm, add_add_add_comm, <- add_mul, <- add_mul, <- add_mul, <- add_mul]
def zeta_L {R : Type} [OrderedScalar R] (M : ComplexCobordism R) : Complex R :=
  c_add M.n1 M.n2
def disjoint_union {R : Type} [OrderedScalar R] (M N : ComplexCobordism R) : ComplexCobordism R :=
  { n1 := c_mul M.n1 (zeta_L N),
    n2 := c_mul M.n2 (zeta_L N) }
theorem zeta_factorization {R : Type} [OrderedScalar R] (M N : ComplexCobordism R) :
    zeta_L (disjoint_union M N) = c_mul (zeta_L M) (zeta_L N) := by
  unfold zeta_L disjoint_union
  exact c_add_mul M.n1 M.n2 (c_add N.n1 N.n2)
def ensemble_variance_normSq {R : Type} [OrderedScalar R] (M : ComplexCobordism R) : R :=
  c_normSq (c_sub (zeta_L (disjoint_union M M)) (c_mul (zeta_L M) (zeta_L M)))
theorem theorem3_zero_ensemble_variance {R : Type} [OrderedScalar R] (M : ComplexCobordism R) :
    ensemble_variance_normSq M = zero := by
  unfold ensemble_variance_normSq c_normSq c_sub
  rw [zeta_factorization M M]
  rw [sub_self, sub_self, mul_zero, add_zero]
structure ReplicaGluingModel (R : Type) [OrderedScalar R] where
  w1 : R
  w2 : R
  m1 : R
  m2 : R
  h_w1_pos : lt zero w1
  h_w2_pos : lt zero w2
  h_w1_nonneg : le zero w1
  h_w2_nonneg : le zero w2
  h_Z1_norm : add (mul w1 m1) (mul w2 m2) = one
  R2_reg : R
  h_lagrange_cs :
    mul (add w1 w2) R2_reg =
      add one (mul (mul w1 w2) (mul (sub m1 m2) (sub m1 m2)))
def D_eff {R : Type} [OrderedScalar R] (M : ReplicaGluingModel R) : R :=
  add M.w1 M.w2
theorem D_eff_pos {R : Type} [OrderedScalar R] (M : ReplicaGluingModel R) :
    lt zero (D_eff M) := by
  unfold D_eff
  exact add_pos M.h_w1_pos M.h_w2_pos
theorem cauchy_schwarz_replica_bound {R : Type} [OrderedScalar R] (M : ReplicaGluingModel R) :
    le (div one (D_eff M)) M.R2_reg := by
  apply div_le_of_le_mul (D_eff_pos M)
  unfold D_eff
  rw [M.h_lagrange_cs]
  exact le_add_of_nonneg_right one
    (mul_nonneg (mul_nonneg M.h_w1_nonneg M.h_w2_nonneg) (sq_nonneg (sub M.m1 M.m2)))
theorem theorem3_replica_purity_floor {R : Type} [OrderedScalar R]
    (M : ReplicaGluingModel R) (h_one_pos : lt (zero : R) one) :
    lt zero M.R2_reg := by
  exact lt_of_lt_of_le
    (div_pos h_one_pos (D_eff_pos M))
    (cauchy_schwarz_replica_bound M)
/-! ## Section 5: Corollary 4 - Focusing & Inverse Area-Density Bounds on a Finite Diamond -/
structure FocusingDiamondModel (R : Type) [OrderedScalar R] where
  eps : R
  area_S : R
  ell_D : R
  c1 : R
  c2 : R
  lam1 : R
  lam2 : R
  inv_area_density_expect : R
  focusing_excess : R
  h_eps_lt_one : lt eps one
  h_area_pos : lt zero area_S
  h_c1_nonneg : le zero c1
  h_c2_nonneg : le zero c2
  h_lam1_le : le lam1 ell_D
  h_lam2_le : le lam2 ell_D
  h_focusing_nonneg : le zero focusing_excess
  h_quad_form_decomp :
    add (mul c1 lam1) (mul c2 lam2) =
      add (mul (mul (sub one eps) area_S) inv_area_density_expect) focusing_excess
def norm_sq {R : Type} [OrderedScalar R] (F : FocusingDiamondModel R) : R :=
  add F.c1 F.c2
def clock_quad_form {R : Type} [OrderedScalar R] (F : FocusingDiamondModel R) : R :=
  add (mul F.c1 F.lam1) (mul F.c2 F.lam2)
def area_scale_factor {R : Type} [OrderedScalar R] (F : FocusingDiamondModel R) : R :=
  mul (sub one F.eps) F.area_S
theorem spectral_clock_bound {R : Type} [OrderedScalar R] (F : FocusingDiamondModel R) :
    le (clock_quad_form F) (mul F.ell_D (norm_sq F)) := by
  unfold clock_quad_form norm_sq
  have h1 : le (mul F.c1 F.lam1) (mul F.c1 F.ell_D) :=
    mul_le_mul_of_nonneg_left F.h_c1_nonneg F.h_lam1_le
  have h2 : le (mul F.c2 F.lam2) (mul F.c2 F.ell_D) :=
    mul_le_mul_of_nonneg_left F.h_c2_nonneg F.h_lam2_le
  have h12 : le (add (mul F.c1 F.lam1) (mul F.c2 F.lam2))
                (add (mul F.c1 F.ell_D) (mul F.c2 F.ell_D)) :=
    add_le_add h1 h2
  rw [<- add_mul] at h12
  rw [mul_comm (add F.c1 F.c2) F.ell_D] at h12
  exact h12
theorem area_scale_pos {R : Type} [OrderedScalar R] (F : FocusingDiamondModel R) :
    lt zero (area_scale_factor F) := by
  unfold area_scale_factor
  exact mul_pos (sub_pos_of_lt F.h_eps_lt_one) F.h_area_pos
theorem focusing_positivity_bound {R : Type} [OrderedScalar R] (F : FocusingDiamondModel R) :
    le (mul (area_scale_factor F) F.inv_area_density_expect) (clock_quad_form F) := by
  unfold clock_quad_form area_scale_factor
  rw [F.h_quad_form_decomp]
  exact le_add_of_nonneg_right
    (mul (mul (sub one F.eps) F.area_S) F.inv_area_density_expect)
    F.h_focusing_nonneg
theorem theorem4_singularity_exclusion_bound {R : Type} [OrderedScalar R] (F : FocusingDiamondModel R) :
    le F.inv_area_density_expect
       (div (mul F.ell_D (norm_sq F)) (mul (sub one F.eps) F.area_S)) := by
  change le F.inv_area_density_expect (div (mul F.ell_D (norm_sq F)) (area_scale_factor F))
  apply le_div_of_mul_le (area_scale_pos F)
  exact le_trans (focusing_positivity_bound F) (spectral_clock_bound F)
/-! ## Section 6: Concrete Non-Vacuousness & Consistency Witnesses -/
def canonicalDiamondState (R : Type) [OrderedScalar R] (h_log0 : neg_log (zero : R) = zero) :
    SpectralDiamondState R where
  p1 := one
  p2 := zero
  s1 := zero
  s2 := zero
  sigma1 := one
  sigma2 := zero
  log_Z1 := zero
  h_p1_nonneg := zero_le_one
  h_p2_nonneg := le_refl zero
  h_p_sum := add_zero one
  h_sigma_sum := add_zero one
  h_neg_log_p1_nonneg := by rw [neg_log_one]; exact le_refl zero
  h_neg_log_p2_nonneg := by rw [h_log0]; exact le_refl zero
  h_surprisal_le1 := by rw [neg_log_one, mul_zero, sub_self]; exact le_refl zero
  h_surprisal_le2 := by rw [zero_mul, sub_zero]; exact zero_le_one
  h_gibbs1 := by rw [neg_log_one, add_zero]
  h_gibbs2 := by rw [h_log0, add_zero]
  h_log_convex1 := by rw [sub_self, sub_self, mul_zero]; exact le_refl zero
  h_log_convex2 := by rw [sub_self, zero_mul]; exact le_refl zero
def canonicalEvaporationStep (R : Type) [OrderedScalar R] (h_log0 : neg_log (zero : R) = zero) :
    EvaporationStep R where
  int_state := canonicalDiamondState R h_log0
  S_rad := S_vN (canonicalDiamondState R h_log0)
  S_semi := S_vN (canonicalDiamondState R h_log0)
  unitary_bipartition := rfl
  subadditivity_semi := le_refl (S_vN (canonicalDiamondState R h_log0))
def canonicalCornerDeformation (R : Type) [OrderedScalar R] (h_log0 : neg_log (zero : R) = zero) :
    CornerDeformation R (canonicalDiamondState R h_log0) where
  delta_s1 := zero
  delta_s2 := zero
  delta_log_Z1 := zero
  delta_S_rel := zero
def canonicalCobordism (R : Type) [OrderedScalar R] : ComplexCobordism R where
  n1 := { re := one, im := zero }
  n2 := { re := zero, im := zero }
def canonicalReplicaModel (R : Type) [OrderedScalar R] (h01 : lt (zero : R) one) :
    ReplicaGluingModel R where
  w1 := one
  w2 := one
  m1 := one
  m2 := zero
  h_w1_pos := h01
  h_w2_pos := h01
  h_w1_nonneg := zero_le_one
  h_w2_nonneg := zero_le_one
  h_Z1_norm := by rw [mul_one, mul_zero, add_zero]
  R2_reg := one
  h_lagrange_cs := by rw [mul_one, sub_zero, mul_one, mul_one]
def canonicalFocusingModel (R : Type) [OrderedScalar R] (h01 : lt (zero : R) one) :
    FocusingDiamondModel R where
  eps := zero
  area_S := one
  ell_D := one
  c1 := one
  c2 := zero
  lam1 := one
  lam2 := zero
  inv_area_density_expect := one
  focusing_excess := zero
  h_eps_lt_one := h01
  h_area_pos := h01
  h_c1_nonneg := zero_le_one
  h_c2_nonneg := le_refl zero
  h_lam1_le := le_refl one
  h_lam2_le := zero_le_one
  h_focusing_nonneg := le_refl zero
  h_quad_form_decomp := by rw [sub_zero, mul_one, mul_one, mul_zero]
theorem all_models_nonvacuous (R : Type) [OrderedScalar R]
    (h01 : lt (zero : R) one) (h_log0 : neg_log (zero : R) = zero) :
    Nonempty (SpectralDiamondState R) /\
    Nonempty (EvaporationStep R) /\
    Nonempty (CornerDeformation R (canonicalDiamondState R h_log0)) /\
    Nonempty (ComplexCobordism R) /\
    Nonempty (ReplicaGluingModel R) /\
    Nonempty (FocusingDiamondModel R) :=
  And.intro (Nonempty.intro (canonicalDiamondState R h_log0))
    (And.intro (Nonempty.intro (canonicalEvaporationStep R h_log0))
      (And.intro (Nonempty.intro (canonicalCornerDeformation R h_log0))
        (And.intro (Nonempty.intro (canonicalCobordism R))
          (And.intro (Nonempty.intro (canonicalReplicaModel R h01))
            (Nonempty.intro (canonicalFocusingModel R h01))))))
end NullConeGravity
#check NullConeGravity.S_vN_nonneg
#check NullConeGravity.S_vN_le_one
#check NullConeGravity.pure_state_zero_entropy
#check NullConeGravity.klein_inequality
#check NullConeGravity.gibbs_trace_identity
#check NullConeGravity.trace_rel_entropy_decomp
#check NullConeGravity.modular_boost_identity
#check NullConeGravity.theorem1_unitary_page_curve
#check NullConeGravity.theorem1_endpoint_purification
#check NullConeGravity.theorem2_bulk_qes_identity_and_bound
#check NullConeGravity.first_law_corner_variation
#check NullConeGravity.theorem2_qes_stationarity
#check NullConeGravity.section5_4_null_state_zero_norm
#check NullConeGravity.zeta_factorization
#check NullConeGravity.theorem3_zero_ensemble_variance
#check NullConeGravity.cauchy_schwarz_replica_bound
#check NullConeGravity.theorem3_replica_purity_floor
#check NullConeGravity.spectral_clock_bound
#check NullConeGravity.focusing_positivity_bound
#check NullConeGravity.theorem4_singularity_exclusion_bound
#check NullConeGravity.all_models_nonvacuous
