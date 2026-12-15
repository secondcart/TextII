import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 26
Title "演習27.2(2)：2倍する写像は乗法を保たない"

Introduction "演習27.2(2)：2倍する写像は乗法を保たない。定義と既習の定理を一つずつ使いましょう。"

/-- 演習27.2(2)：2倍する写像は乗法を保たない。 -/
Statement : ¬ (∀ m n : ℤ, (TextII.evenDouble (m * n)).val = (TextII.evenDouble m).val * (TextII.evenDouble n).val) := by
  Hint "乗法を保つと仮定します。"
  intro h
  Hint "1と1を代入します。"
  have he := h 1 1
  Hint "2倍の定義を展開します。"
  change (2 : ℤ) * (1 * 1) = (2 * 1) * (2 * 1) at he
  Hint "2と4の等号は矛盾です。"
  norm_num at he

NewTheorem TextII.evenAddIsoMap

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
