/- 001-xor-fold.lean — AI-TASK 001 形式化核心（Lean 4 core，无 Mathlib 依赖）

   pairStep 的 size 账目：精确等式 sum(step xs) = sum(xs) + 2·(|xs|/2)，
   由此 naive 界（+5·len）与 corrected 界（2·sum+5·len）恒真。

   ✅ 验证状态：Lean 4.36.0 本机编译通过（RC=0，0 sorry，零报错），2026-12-22。
   数学证明见同目录 001-xor-fold-pairstep-size-bound.md（自足，含全部精确算术）。
   验证方法：将其放入任一 Lean 4 项目（或 `lake env lean` 直接跑），core 即可。 -/

namespace AiTask001
abbrev ℕ := Nat

/-- pairStep 的 size 镜像：相邻两两配对，每对输出 size = a + b + 2
    （xorF 的 size 公式），奇数长度的尾元素原样通过。 -/
def step : List ℕ → List ℕ
  | a :: b :: rest => (a + b + 2) :: step rest
  | [a] => [a]
  | [] => []

def sumList : List ℕ → ℕ
  | [] => 0
  | a :: rest => a + sumList rest

/-- 精确等式（任务卡 001 引理 1）。 -/
theorem step_sum : ∀ xs : List ℕ,
    sumList (step xs) = sumList xs + 2 * (xs.length / 2)
  | [] => by simp [step, sumList]
  | [a] => by simp [step, sumList]
  | a :: b :: rest => by
      have h := step_sum rest
      simp only [step, sumList, List.length_cons]
      rw [h, Nat.add_assoc, Nat.add_assoc]
      have hd : (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 := by omega
      rw [hd, Nat.mul_add, Nat.mul_one]
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- naive 界（系数 5）与 corrected 界（系数 2 倍 S）恒真
    —— Claim A 的 audit 反例不存在，Claim B 成立。 -/
theorem two_mul_div_two_le (n : ℕ) : 2 * (n / 2) ≤ n := by
  rw [Nat.mul_comm]
  exact Nat.div_mul_le_self n 2

theorem le_mul_two (n : ℕ) : n ≤ 2 * n := by
  rw [Nat.mul_comm]
  exact Nat.le_mul_of_pos_right _ (by decide)

theorem le_mul_five (n : ℕ) : n ≤ 5 * n := by
  rw [Nat.mul_comm]
  exact Nat.le_mul_of_pos_right _ (by decide)

theorem corollaries (xs : List ℕ) :
    sumList (step xs) ≤ sumList xs + 5 * xs.length
    ∧ sumList (step xs) ≤ 2 * sumList xs + 5 * xs.length := by
  have h := step_sum xs
  rw [h]
  refine And.intro ?_ ?_
  · exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (two_mul_div_two_le xs.length))
      (Nat.add_le_add (Nat.le_refl _) (le_mul_five xs.length))
  · exact Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (two_mul_div_two_le xs.length))
      (Nat.add_le_add (le_mul_two (sumList xs)) (le_mul_five xs.length))

/-- 精确界不可再收紧：等式本身即上确界（引理 1 为等式）。 -/
theorem exact_bound (xs : List ℕ) :
    sumList (step xs) = sumList xs + 2 * (xs.length / 2) :=
  step_sum xs

end AiTask001
