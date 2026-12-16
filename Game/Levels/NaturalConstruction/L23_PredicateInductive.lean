import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 23
Title "基底段階と帰納段階から帰納的集合を作る"

Introduction "基底段階と帰納段階から帰納的集合を作る。仮定と証明目標を確認しましょう。"

/-- 基底段階と帰納段階から帰納的集合を作る。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P) := by
  Hint "帰納性の二条件を証明します。"
  Hint (hidden := true) "入力例：`constructor`。変数名は画面に合わせてください。"
  constructor
  Hint "0 は ω に属し P も満たします。"
  Hint (hidden := true) "入力例：`exact ⟨TextII.omegaZero z s I, h0⟩`。変数名は画面に合わせてください。"
  exact ⟨TextII.omegaZero z s I, h0⟩
  Hint "性質 P を満たす ω の元を取ります。"
  Hint (hidden := true) "入力例：`intro n hn`。変数名は画面に合わせてください。"
  intro n hn
  Hint "後者も ω に属し帰納段階から P を満たします。"
  Hint (hidden := true) "入力例：`exact ⟨TextII.omegaSucc z s I n hn.1, hStep n hn.1 hn.2⟩`。変数名は画面に合わせてください。"
  exact ⟨TextII.omegaSucc z s I n hn.1, hStep n hn.1 hn.2⟩

NewTheorem TextII.omegaPredicateSubset

Conclusion "基底段階と帰納段階から帰納的集合を作るを証明できました。\n\n### 証明の流れとLeanの対応\n1. 結論を構成する条件を個別に示す。 帰納性の二条件を証明します。 Lean：`constructor`\n2. 得られた証明を現在の結論に適用する。 0 は ω に属し P も満たします。 Lean：`exact ⟨TextII.omegaZero z s I, h0⟩`\n3. 仮定を置くか、任意の対象を固定する。 性質 P を満たす ω の元を取ります。 Lean：`intro n hn`\n4. 得られた証明を現在の結論に適用する。 後者も ω に属し帰納段階から P を満たします。 Lean：`exact ⟨TextII.omegaSucc z s I n hn.1, hStep n hn.1 hn.2⟩`"
