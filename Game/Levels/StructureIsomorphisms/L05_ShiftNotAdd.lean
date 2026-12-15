import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 5
Title "演習27.2(1)の具体例：全単射でも加法を保たない"

Introduction "記述式の演習27.2(1)：全単射だけではなく指定された演算や関係の保存（逆方向も）を確認する必要があります。一つの写像の失敗は二対象の非同型を意味しません。"

/-- 演習27.2(1)の具体例：全単射でも加法を保たない。 -/
Statement : ¬ TextII.PreservesAdd TextII.shiftEquiv := by
  Hint "加法を保つと仮定します。"
  intro h
  Hint "0と0を代入して反例を作ります。"
  have h0 := h 0 0
  Hint "写像の定義を展開して整数の等式にします。"
  change ((0 : ℤ) + 0) + 1 = (0 + 1) + (0 + 1) at h0
  Hint "1と2の等号は矛盾です。"
  norm_num at h0

NewDefinition TextII.PreservesAdd
NewTheorem TextII.shiftInverse

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
