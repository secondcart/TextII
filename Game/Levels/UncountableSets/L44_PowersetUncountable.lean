import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 44
Title "総仕上げ：自然数の冪集合は非可算"

Introduction "総仕上げ：自然数の冪集合は非可算。\n\nこの問題の最初の方針：得られた証明を現在の結論に適用する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 総仕上げ：自然数の冪集合は非可算。 -/
Statement : ¬ Countable (Set ℕ) := by
  Hint "0–1無限列から自然数の部分集合への全単射は特に単射です。"
  Hint (hidden := true) "入力例：`exact TextII.notCountableOfInj TextII.bitsSetEquiv TextII.bitsSetEquiv.injective TextII.bitSeqNotCountable`。変数名は画面に合わせてください。"
  exact TextII.notCountableOfInj TextII.bitsSetEquiv TextII.bitsSetEquiv.injective TextII.bitSeqNotCountable


Conclusion "第20ワールドの総仕上げです。次は任意の集合に対するCantorの定理へ進みます。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 0–1無限列から自然数の部分集合への全単射は特に単射です。 Lean：`exact TextII.notCountableOfInj TextII.bitsSetEquiv TextII.bitsSetEquiv.injective TextII.bitSeqNotCountable`"
