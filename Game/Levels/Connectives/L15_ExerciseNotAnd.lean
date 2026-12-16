import Game.Topics.Connectives

World "Connectives"
Level 15
Title "連言の否定"

Introduction "
¬ (P(n) ∧ Q(n)) を日本語で読みましょう。第7問の一般法則を利用します。第14問の式との違いを意識してください。
"

/-- 連言の否定。 -/
Statement (n : ℤ) : ¬ (Even n ∧ 3 ∣ n) ↔ (¬ Even n ∨ ¬ (3 ∣ n)) := by
  Hint (strict := true) "「両方は成り立たない」は少なくとも一つの否定が成り立つことです。連言の否定の法則をこの二条件に使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.deMorganAnd (Even {n}) (3 ∣ {n})`"
  exact TextII.deMorganAnd (Even n) (3 ∣ n)

Conclusion "
### 紙の証明
両方同時には成り立たないとする。n が偶数でなければよい。偶数なら 3 の倍数ではあり得ない。逆にどちらか一つでも否定されれば、両方が成り立つという仮定に矛盾する。
"
