import Game.Topics.Relations

World "Relations"
Level 27
Title "補充演習：厳密な大小関係は反射的でない"

Introduction "
反射性を否定するには、自分自身と関係にない元を一つ選べば十分です。

途中で `TextII.lessRel 0 0` が分かると、どの条件に使えるでしょうか。
"

/-- 補充演習：厳密な大小関係は反射的でない。 -/
Statement : ¬ TextII.RelRefl TextII.lessRel := by
  Hint (strict := true) "反射性が成立すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "全称命題の形に展開します。"
  Hint (hidden := true) (strict := true) "入力例　`unfold TextII.RelRefl at {h}`"
  unfold TextII.RelRefl at h
  Hint (strict := true) "具体的な整数 0 に適用します。途中で使う `TextII.lessRel 0 0` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h0 : TextII.lessRel 0 0 := {h} 0`"
  have h0 : TextII.lessRel 0 0 := h 0
  Hint (strict := true) "関係の定義を展開します。仮定の型を定義の中身で読み替えます。"
  Hint (hidden := true) (strict := true) "入力例　`change (0 : ℤ) < 0 at {h0}`"
  change (0 : ℤ) < 0 at h0
  Hint (strict := true) "0 < 0 は矛盾です。"
  Hint (hidden := true) (strict := true) "入力例　`norm_num at {h0}`"
  norm_num at h0

NewTheorem TextII.evenDiffTrans

Conclusion "
### 紙の証明
反射的なら、どの整数も自分自身より小さいことになる。特に 0 を代入して 0 < 0 を得るが、これは偽である。一つの反例だけで反射性を否定できる。
"
