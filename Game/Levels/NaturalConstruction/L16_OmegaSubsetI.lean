import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 16
Title "ω は出発点 I の部分集合"

Introduction "
第15問では `I` の帰納性を使いませんでした。今度は `ω ⊆ I` を示すために、どこで `hI` が必要でしょうか。
"

/-- ω は出発点 I の部分集合。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (hI : TextII.IsInductiveSet z s I) : TextII.omegaOf z s I ⊆ I := by
  Hint "共通部分に属する元を一つ固定します。"
  Hint (hidden := true) "入力例　`intro x hx`"
  intro x hx
  Hint "`Set.mem_sInter.mp` に、候補として `{I}` を指定します。第11問がその資格を保証します。"
  Hint (hidden := true) "入力例　`exact Set.mem_sInter.mp {hx} {I} (TextII.inductiveCandidate {z} {s} {I} {hI})`"
  exact Set.mem_sInter.mp hx I (TextII.inductiveCandidate z s I hI)

NewTheorem TextII.omegaSubsetI
DisabledTheorem TextII.omegaSubsetI

Conclusion "
### 証明を振り返る
第11問により、帰納的な `I` 自身も候補の一つです。すべての候補に属する元なら、特に `I` に入ります。これで ω も `I` の帰納的部分集合だと分かりました。
"
