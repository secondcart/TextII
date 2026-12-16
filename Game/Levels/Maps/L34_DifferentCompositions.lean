import Game.Topics.Maps

World "Maps"
Level 34
Title "二つの合成写像は異なる"

Introduction "
倍にする操作と 1 を足す操作を比べます。結合する順序と、関数を適用する順序は区別しましょう。

全ての入力で一致することと、一つの反例があることを使い分けます。
"

/-- 二つの合成写像は異なる。 -/
Statement : TextII.addOne ∘ TextII.doubleMap ≠ TextII.doubleMap ∘ TextII.addOne := by
  Hint (strict := true) "二つの写像が等しいと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "入力0に対する出力の等号を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`have hv := congrArg (fun k : ℝ → ℝ => k 0) {h}`"
  have hv := congrArg (fun k : ℝ → ℝ => k 0) h
  Hint (strict := true) "定義を展開して具体的な等号にします。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change 2 * (0 : ℝ) + 1 = 2 * (0 + 1) at {hv}`"
  change 2 * (0 : ℝ) + 1 = 2 * (0 + 1) at hv
  Hint (strict := true) "1と2の等号は成立しないので矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {hv}`"
  norm_num at hv

NewTheorem TextII.doubleAfterAdd TextII.differentCompositions

Conclusion "
### 紙の証明
二つの関数が等しければ、0 を入力した結果も等しくなるはずです。ところが一方は 1、他方は 2 です。一つの入力で違いが見つかれば、関数が異なることが従います。
"
