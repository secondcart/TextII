import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 54
Title "平方根の切断は下に閉じている"

Introduction "
平方根を有理数として仮定せず、非正の数と平方が 2 より小さい数を集めます。`TextII.mem_sqrtCut` で所属をこの二つの場合に分けられます。

式を整理して `y ≤ 0 ∨ y ^ 2 < 2` という形で考えてみましょう。
"

/-- 平方根の切断は下に閉じている。 -/
Statement : ∀ x ∈ TextII.sqrtCut, ∀ y : ℚ, y < x → y ∈ TextII.sqrtCut := by
  Hint (strict := true) "任意の二つの元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx y hy`"
  intro x hx y hy
  Hint (strict := true) "仮定を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.mem_sqrtCut] at {hx}`"
  rw [TextII.mem_sqrtCut] at hx
  Hint (strict := true) "目標を展開します。"
  Hint (hidden := true) (strict := true) "入力例　`rw [TextII.mem_sqrtCut]`"
  rw [TextII.mem_sqrtCut]
  Hint (strict := true) "{y} が非正かどうかで場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases h : {y} ≤ 0`"
  by_cases h : y ≤ 0
  Hint (strict := true) "目標は `{y} ≤ 0 ∨ {y} ^ 2 < 2` です。非正なら左側の条件です。"
  Hint (hidden := true) (strict := true) "入力例　`exact Or.inl {h}`"
  exact Or.inl h
  Hint (strict := true) "正の場合には平方を比較します。"
  Hint (hidden := true) (strict := true) "入力例　`right`"
  right
  Hint (strict := true) "途中で使う `0 < {x}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hx0 : 0 < {x} := by linarith`"
  have hx0 : 0 < x := by linarith
  Hint (strict := true) "{x} の平方は2未満です。途中で使う `{x} ^ 2 < 2` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hs := {hx}.resolve_left (not_le_of_gt {hx0})`"
  have hs := hx.resolve_left (not_le_of_gt hx0)
  Hint (strict := true) "正の数の平方の比較から結論します。"
  Hint (hidden := true) (strict := true) "入力例　`nlinarith [mul_pos (show 0 < {x} - {y} by linarith) (show 0 < {x} + {y} by linarith)]`"
  nlinarith [mul_pos (show 0 < x - y by linarith) (show 0 < x + y by linarith)]

NewTheorem TextII.sqrtCutProper

Conclusion "
### 紙の証明
切断の元 x より小さい y を取る。y が非正なら定義から入る。y が正なら 0 < y < x であり、x は正だから x² < 2 を満たす。よって y² < x² < 2 となり、やはり切断に入る。
"
