import Game.Topics.Connectives

World "Connectives"
Level 15
Title "演習2.4(4)：連言の否定"

Introduction "
¬ (P(n) ∧ Q(n)) を日本語で読みましょう。第7問の一般法則を利用します。第14問の式との違いを意識してください。
"

/-- 演習2.4(4)：連言の否定。表示された命題を証明してください。 -/
Statement (n : ℤ) : ¬ (Even n ∧ 3 ∣ n) ↔ (¬ Even n ∨ ¬ (3 ∣ n)) := by
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact TextII.deMorganAnd (Even n) (3 ∣ n)` とします。"
  exact TextII.deMorganAnd (Even n) (3 ∣ n)



Conclusion "
「n が偶数かつ3の倍数であるわけではない」。少なくとも一方が成り立ちません。第14問との違いを n = 2 で説明できますか。
"
