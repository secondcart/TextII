import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 26
Title "帰納段階で後者の元を調べる"

Introduction "
`n ∈ ω` とし、`n` の元はすべて ω に属すると仮定します。`s n` に加わる元には、この帰納法の仮定をそのまま使えるでしょうか。
"

/-- 帰納段階で後者の元を調べる。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (I : Set U) (hs : TextII.SuccMapSpec E s) (n : U) (hn : n ∈ TextII.omegaOf z s I) (ih : ∀ x : U, E x n → x ∈ TextII.omegaOf z s I) : ∀ x : U, E x (s n) → x ∈ TextII.omegaOf z s I := by
  Hint "後者に入る対象を一つ受け取ります。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "`{hs}` の順方向で、古い元と新しく加えた元に場合分けします。"
  Hint (hidden := true) (strict := true) "入力例　`rcases ({hs} {n} {x}).mp {hx} with hm | heq`"
  rcases (hs n x).mp hx with hm | heq
  Hint "もともと `{n}` に入っていた元には帰納法の仮定が使えます。"
  Hint (hidden := true) "入力例　`exact {ih} {x} {hm}`"
  exact ih x hm
  Hint "新しく加えた元なら、等式で `{x}` を `{n}` に替えます。"
  Hint (hidden := true) "入力例　`rw [{heq}]`"
  rw [heq]
  Hint "`{n}` 自身の ω への所属はどの仮定ですか。"
  Hint (hidden := true) "入力例　`exact {hn}`"
  exact hn

NewTheorem TextII.omegaMembersStep
DisabledTheorem TextII.omegaMembersStep

Conclusion "
### 紙の証明
`x` が `s n` に属するとします。`x` がもともと `n` の元なら、帰納法の仮定で ω に入ります。`x = n` なら、`n ∈ ω` から同じ結論が得られます。これで後者の元をすべて調べました。
"
