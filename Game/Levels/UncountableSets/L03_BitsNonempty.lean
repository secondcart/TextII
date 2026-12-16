import Game.Topics.UncountableSets

open Set
open scoped Topology BigOperators

World "UncountableSets"
Level 3
Title "0–1無限列全体は空でない"

Introduction "0–1無限列全体は空でない。\n\nこの問題の最初の方針：得られた証明を現在の結論に適用する。まず表示ヒントを参考に考え、入力が分からなければ Next hint を開きましょう。"

/-- 0–1無限列全体は空でない。 -/
Statement : Nonempty TextII.BitSeq := by
  Hint "すべての成分が0の列を証人に選びます。"
  Hint (hidden := true) "入力例：`exact ⟨TextII.zeroSeq⟩`。変数名は画面に合わせてください。"
  exact ⟨TextII.zeroSeq⟩

NewDefinition TextII.BitSeq

Conclusion "証明完了。次の問題でも今回の考え方を利用します。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 すべての成分が0の列を証人に選びます。 Lean：`exact ⟨TextII.zeroSeq⟩`"
