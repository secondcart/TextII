import Game.Doc.Support
import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 63
Title "発展：有理数には上限が存在しない"

Introduction "
平方が2の有理数はないという既習の結果は hNoSquare として明示します。実数の存在や平方根は使用しません。
"

/-- 発展：有理数には上限が存在しない。 -/
Statement (hNoSquare : ∀ s : ℚ, s ^ 2 ≠ 2) : ¬ ∃ s : ℚ, IsLUB TextII.sqrtCut s := by
  Hint (strict := true) "上限が存在すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "上限とその性質を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨s, hs⟩`"
  rcases h with ⟨s, hs⟩
  Hint (strict := true) "1は切断に属します。途中で使う `1 ∈ TextII.sqrtCut` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h1 : (1 : ℚ) ∈ TextII.sqrtCut := by change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2; norm_num`"
  have h1 : (1 : ℚ) ∈ TextII.sqrtCut := by change (1 : ℚ) ≤ 0 ∨ (1 : ℚ) ^ 2 < 2; norm_num
  Hint (strict := true) "上限は上界なので1以上です。途中で使う `1 ≤ {s}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hle : (1 : ℚ) ≤ {s} := {hs}.1 {h1}`"
  have hle : (1 : ℚ) ≤ s := hs.1 h1
  Hint (strict := true) "したがって正です。途中で使う `0 < {s}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hp : 0 < {s} := by linarith`"
  have hp : 0 < s := by linarith
  Hint (strict := true) "平方が2未満かどうかで分けます。"
  Hint (hidden := true) (strict := true) "入力例　`by_cases hlt : {s} ^ 2 < 2`"
  by_cases hlt : s ^ 2 < 2
  Hint (strict := true) "第一の場合は上限より大きい切断の元が得られます。"
  Hint (hidden := true) (strict := true) "入力例　`have hm : TextII.sqrtStep {s} ∈ TextII.sqrtCut := Or.inr (TextII.sqrtStepBelow {s} {hp} {hlt})`"
  have hm : TextII.sqrtStep s ∈ TextII.sqrtCut := Or.inr (TextII.sqrtStepBelow s hp hlt)
  Hint (strict := true) "上界の条件に矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact (not_lt_of_ge ({hs}.1 {hm})) (TextII.sqrtStepLarger {s} {hp} {hlt})`"
  exact (not_lt_of_ge (hs.1 hm)) (TextII.sqrtStepLarger s hp hlt)
  Hint (strict := true) "平方が2と等しい場合は仮定で除外されます。"
  Hint (hidden := true) (strict := true) "入力例　`have hgt : 2 < {s} ^ 2 := lt_of_le_of_ne (le_of_not_gt {hlt}) (Ne.symm ({hNoSquare} {s}))`"
  have hgt : 2 < s ^ 2 := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm (hNoSquare s))
  Hint (strict := true) "更新式の三つの性質を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.sqrtStepAbove {s} {hp} {hgt} with ⟨hp', hlt', hsq'⟩`"
  rcases TextII.sqrtStepAbove s hp hgt with ⟨hp', hlt', hsq'⟩
  Hint (strict := true) "更新式も上界です。途中で使う `TextII.sqrtStep {s} ∈ upperBounds TextII.sqrtCut` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have hub : TextII.sqrtStep {s} ∈ upperBounds TextII.sqrtCut := TextII.sqrtCutUpper _ {hp'} {hsq'}`"
  have hub : TextII.sqrtStep s ∈ upperBounds TextII.sqrtCut := TextII.sqrtCutUpper _ hp' hsq'
  Hint (strict := true) "上限は全ての上界以下であることに矛盾します。"
  Hint (hidden := true) (strict := true) "入力例　`exact (not_lt_of_ge ({hs}.2 {hub})) {hlt'}`"
  exact (not_lt_of_ge (hs.2 hub)) hlt'

NewDefinition IsLUB
NewTheorem TextII.sqrtStepAbove Ne.symm lt_of_le_of_ne

Conclusion "
### 証明を振り返る
上限候補は 1 以上です。平方が 2 未満なら切断内にさらに大きい元があり、2 を超えるならさらに小さい上界があります。等号も仮定で除かれるため、有理数の上限は存在しません。
"
