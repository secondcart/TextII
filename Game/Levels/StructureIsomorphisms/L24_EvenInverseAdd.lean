import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 24
Title "偶数から整数への逆写像も加法を保つ"

Introduction "偶数から整数への逆写像も加法を保つ。定義と既習の定理を一つずつ使いましょう。"

/-- 偶数から整数への逆写像も加法を保つ。 -/
Statement : TextII.PreservesAdd TextII.evenEquiv.symm := by
  Hint "一般の逆写像の定理を適用します。"
  apply TextII.inversePreservesAdd
  Hint "正方向は2倍写像です。"
  change TextII.PreservesAdd TextII.evenDouble
  Hint "証明済みの加法保存を使います。"
  exact TextII.evenDoubleAdd

NewDefinition TextII.evenEquiv
NewTheorem TextII.inversePreservesAdd

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
