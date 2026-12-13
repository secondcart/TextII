import Game.Topics.Relations

World "Relations"
Level 11
Title "等号の推移性"

Introduction "RelTrans R は R a b と R b c から R a c を導けることです。等号の場合は a=b, b=c をつなぎます。hab.trans hbc や calc でも書けますが、ゲームでは既習の rw を使います。"

/-- 等号の推移性。表示された命題を証明してください。 -/
Statement {α : Type*} : TextII.RelTrans (fun a b : α => a = b) := by
  Hint "推移性の定義を展開します。"
  unfold TextII.RelTrans
  Hint "三つの対象と二つの等号を導入します。"
  intro a b c hab hbc
  Hint "a を b に書き換えます。"
  rw [hab]
  Hint "残った b = c は仮定 hbc です。"
  exact hbc

NewDefinition TextII.RelTrans

Conclusion "推移性は二つの関係をつなぐ性質です。"
