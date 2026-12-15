import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 25
Title "AddEquivから加法の保存を取り出す"

Introduction "AddEquiv は加法を保つ Equiv です。構造を含む型を用意すれば同じ性質を毎回証明し直す必要はありません。"

/-- AddEquivから加法の保存を取り出す。 -/
Statement (m n : ℤ) : TextII.evenAddEquiv (m + n) = TextII.evenAddEquiv m + TextII.evenAddEquiv n := by
  Hint "加法同型の加法保存の性質を使います。"
  exact TextII.evenAddEquiv.map_add m n

NewDefinition TextII.evenAddEquiv AddEquiv
NewTheorem TextII.evenInverseAdd

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
