import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 45
Title "有理数は可算無限"

Introduction "
第43問は有理数に番号を付け、第44問は自然数を有理数に埋め込みました。第6問で使った定理に、この二つをどちらの順で渡しますか。
"

/-- 有理数は可算無限。 -/
Statement : TextII.CountablyInfinite ℚ := by
  Hint (strict := true) "証明済みの可算性を局所型クラスとして利用します。"
  Hint (hidden := true) (strict := true) "入力例　`letI : Countable ℚ := TextII.rationalsCountable`"
  letI : Countable ℚ := TextII.rationalsCountable
  Hint (strict := true) "有理数から自然数への単射を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩`"
  rcases Countable.exists_injective_nat ℚ with ⟨f, hf⟩
  Hint (strict := true) "第44問の写像を `Nat.cast` と書き、第18回第26問の定理に二つの単射を渡します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases TextII.schroederBernstein (Nat.cast : ℕ → ℚ) {f} TextII.natRatInj {hf} with ⟨g, hg⟩`"
  rcases TextII.schroederBernstein (Nat.cast : ℕ → ℚ) f TextII.natRatInj hf with ⟨g, hg⟩
  Hint "`Equiv.ofBijective` で逆写像を備えた対応を作り、その存在を示します。"
  Hint (hidden := true) "入力例　`exact ⟨Equiv.ofBijective {g} {hg}⟩`"
  exact ⟨Equiv.ofBijective g hg⟩

NewTheorem TextII.natRatInj

Conclusion "
### 紙の証明
可算性から有理数を自然数へ送る単射が得られます。逆向きには第44問の単射があります。Schröder–Bernstein の定理で自然数から有理数への全単射を得て、`Equiv.ofBijective` で逆写像を備えた対応にします。この構成では古典的選択を使います。
"
