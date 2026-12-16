import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 18
Title "分割から作る関係：対称性"

Introduction "同じブロックに属するという関係は、分割の条件がなくても対称的です。"

/-- 分割から作る関係：対称性。表示された命題を証明してください。 -/
Statement {α : Type*} (P : Set (Set α)) : TextII.RelSymm (TextII.sameBlock P) := by
  Hint "a と b が同じブロックに属すると仮定します。"
  Hint (hidden := true) "入力例：`intro a b hab`。変数名は画面に合わせてください。"
  intro a b hab
  Hint "共通のブロックと二つの所属を取り出します。"
  Hint (hidden := true) "入力例：`rcases hab with ⟨S, hS, ha, hb⟩`。変数名は画面に合わせてください。"
  rcases hab with ⟨S, hS, ha, hb⟩
  Hint "同じブロックで所属の順序を逆にします。"
  Hint (hidden := true) "入力例：`exact ⟨S, hS, hb, ha⟩`。変数名は画面に合わせてください。"
  exact ⟨S, hS, hb, ha⟩


Conclusion "対称性の証明では所属の順序を入れ替えるだけです。\n\n### 証明の流れとLeanの対応\n1. 仮定を置くか、任意の対象を固定する。 a と b が同じブロックに属すると仮定します。 Lean：`intro a b hab`\n2. 仮定を分解し、必要な証人や条件を取り出す。 共通のブロックと二つの所属を取り出します。 Lean：`rcases hab with ⟨S, hS, ha, hb⟩`\n3. 得られた証明を現在の結論に適用する。 同じブロックで所属の順序を逆にします。 Lean：`exact ⟨S, hS, hb, ha⟩`"
