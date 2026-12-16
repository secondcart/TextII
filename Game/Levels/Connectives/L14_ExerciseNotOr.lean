import Game.Topics.Connectives

World "Connectives"
Level 14
Title "演習2.4(3)：選言の否定"

Introduction "
¬ (P(n) ∨ Q(n)) を日本語で読みましょう。第8問で証明した一般法則の定理 `TextII.deMorganOr` に具体的な命題を代入します。
"

/-- 演習2.4(3)：選言の否定。表示された命題を証明してください。 -/
Statement (n : ℤ) : ¬ (Even n ∨ 3 ∣ n) ↔ (¬ Even n ∧ ¬ (3 ∣ n)) := by
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact TextII.deMorganOr (Even n) (3 ∣ n)` とします。"
  exact TextII.deMorganOr (Even n) (3 ∣ n)

NewTheorem TextII.deMorganOr

Conclusion "
「n は偶数でも3の倍数でもない」。選言の否定は二つの否定の連言です。
"
