import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 31
Title "無限降下：列の値全体の内部に先行元が存在する"

Introduction "
正則性公理によれば、空でない集合 C には、C と元を一つも共有しない元があります。所属をたどって元の場所に戻れるとしたら、この性質と両立するでしょうか。

x が列の第 n 項に等しいことを得ます。
"

/-- 無限降下：列の値全体の内部に先行元が存在する。 -/
Statement {U : Type*} (E : U → U → Prop) (s : ℕ → U) (hStep : ∀ n : ℕ, E (s (n + 1)) (s n)) (X : U) (hX : ∀ z : U, E z X ↔ ∃ n : ℕ, z = s n) : ∀ x : U, E x X → ∃ y : U, E y X ∧ E y x := by
  Hint (strict := true) "値全体 {X} の任意の元 x を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "{x} が列の第 n 項に等しいことを得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases ({hX} {x}).mp {hx} with ⟨n, hn⟩`"
  rcases (hX x).mp hx with ⟨n, hn⟩
  Hint (strict := true) "次の項を先行元として選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{s} ({n} + 1), ?_, ?_⟩`"
  refine ⟨s (n + 1), ?_, ?_⟩
  Hint (strict := true) "目標は `{E} ({s} ({n} + 1)) {X}` です。次の項も {X} に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ({hX} ({s} ({n} + 1))).mpr ⟨{n} + 1, rfl⟩`"
  exact (hX (s (n + 1))).mpr ⟨n + 1, rfl⟩
  Hint (strict := true) "{x} を第 {n} 項に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hn}]`"
  rw [hn]
  Hint (strict := true) "列が所属関係で下り続けるという仮定を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hStep} {n}`"
  exact hStep n

Conclusion "
### 証明を振り返る
列の値 x を第 n 項と書けば、次の項は x に属し、同時に列の値全体の中にもあります。したがってどの項にも内部の先行元があります。
"
