import Game.Topics.Connectives

World "Connectives"
Level 13
Title "演習2.4(2)：選言"

Introduction "
P(n) ∨ Q(n) を日本語で読みましょう。仮定は連言です。第3問と同じ考え方を整数の命題に使います。今回は右側を使う方針を練習します。
"

/-- 演習2.4(2)：選言。表示された命題を証明してください。 -/
Statement (n : ℤ) (h : Even n ∧ 3 ∣ n) : Even n ∨ 3 ∣ n := by
  Hint "仮定を分解し、必要な証人や条件を取り出す。"
  Hint (hidden := true) "`rcases {h} with ⟨he, h3⟩` で分けます。"
  rcases h with ⟨he, h3⟩
  Hint "選言の右側を示す。"
  Hint (hidden := true) "`right` で3の倍数性を選びます。"
  right
  Hint "得られた証明を現在の結論に適用する。"
  Hint (hidden := true) "`exact {h3}` で示します。"
  exact h3



Conclusion "
「n は偶数または3の倍数である（両方を含む）」。左側を選ぶ別解も正しいです。
"
