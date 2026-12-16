import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 15
Title "一般の選択を可算族に特殊化する"

Introduction "可算選択は一般の選択の特殊な場合です。第19ワールドで可算個の可算集合の和を扱ったときには、列挙写像を同時に選ぶ必要がありました。"

/-- 一般の選択を可算族に特殊化する。 -/
Statement {α : Type*} (A : ℕ → Set α) (hA : ∀ n, (A n).Nonempty) : ∃ c : ℕ → α, TextII.IsChoiceFunction A c := by
  Hint "一般の選択関数の存在を自然数添字に適用します。"
  Hint (hidden := true) "入力例：`exact TextII.choiceExists A hA`。変数名は画面に合わせてください。"
  exact TextII.choiceExists A hA

NewTheorem TextII.midpointMem

Conclusion "一般の選択を可算族に特殊化するを証明できました。\n\n### 証明の流れとLeanの対応\n1. 得られた証明を現在の結論に適用する。 一般の選択関数の存在を自然数添字に適用します。 Lean：`exact TextII.choiceExists A hA`"
