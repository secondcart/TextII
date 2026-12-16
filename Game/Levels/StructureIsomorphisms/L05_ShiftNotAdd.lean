import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 5
Title "全単射でも加法を保たない"

Introduction "
記述式の全単射だけではなく指定された演算や関係の保存（逆方向も）を確認する必要があります。一つの写像の失敗は二対象の非同型を意味しません。
"

/-- 全単射でも加法を保たない。 -/
Statement : ¬ TextII.PreservesAdd TextII.shiftEquiv := by
  Hint (strict := true) "加法を保つと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "0と0を代入して反例を作ります。途中で使う `TextII.shiftEquiv (0 + 0) = TextII.shiftEquiv 0 + TextII.shiftEquiv 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h0 := {h} 0 0`"
  have h0 := h 0 0
  Hint (strict := true) "写像の定義を展開して整数の等式にします。"
  Hint (hidden := true) (strict := true) "入力例　`change ((0 : ℤ) + 0) + 1 = (0 + 1) + (0 + 1) at {h0}`"
  change ((0 : ℤ) + 0) + 1 = (0 + 1) + (0 + 1) at h0
  Hint (strict := true) "1と2の等号は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {h0}`"
  norm_num at h0

NewDefinition TextII.PreservesAdd
NewTheorem TextII.shiftInverse

Conclusion "
### 紙の証明
1 だけ移動する写像が加法を保つと仮定して、二つの入力をともに 0 とする。和を先に取ると出力は 1 であるが、出力どうしを加えると 2 になる。したがって加法を保たない。
"
