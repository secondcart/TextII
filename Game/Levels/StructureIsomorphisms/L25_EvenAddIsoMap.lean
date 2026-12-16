import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 25
Title "AddEquivから加法の保存を取り出す"

Introduction "AddEquiv は加法を保つ Equiv です。構造を含む型を用意すれば同じ性質を毎回証明し直す必要はありません。"

/-- AddEquivから加法の保存を取り出す。 -/
Statement (m n : ℤ) : TextII.evenAddEquiv (m + n) = TextII.evenAddEquiv m + TextII.evenAddEquiv n := by
  Hint "加法同型の加法保存の性質を使います。"
  Hint (hidden := true) "入力例：`exact TextII.evenAddEquiv.map_add m n`。変数名は画面に合わせてください。"
  exact TextII.evenAddEquiv.map_add m n

NewDefinition TextII.evenAddEquiv AddEquiv
NewTheorem TextII.evenInverseAdd

Conclusion "この問題をクリアしました。次の問題へ進みましょう。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 加法同型の加法保存の性質を使います。 Lean：`exact TextII.evenAddEquiv.map_add m n`"
