import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 23
Title "基底段階と帰納段階から帰納的集合を作る"

Introduction "
性質 P の成り立つ自然数を集めます。基底と帰納段階を示せばこの集合が帰納的になるので、ω の最小性が使えます。

ここで示すのは `TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P)` です。
"

/-- 基底段階と帰納段階から帰納的集合を作る。 -/
Statement {U : Type*} (z : U) (s : U → U) (I : Set U) (P : U → Prop) (h0 : P z) (hStep : ∀ n ∈ TextII.omegaOf z s I, P n → P (s n)) : TextII.IsInductiveSet z s (TextII.omegaPredicate z s I P) := by
  Hint (strict := true) "帰納性の二条件を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "0 は ω に属し {P} も満たします。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨TextII.omegaZero {z} {s} {I}, {h0}⟩`"
  exact ⟨TextII.omegaZero z s I, h0⟩
  Hint (strict := true) "性質 {P} を満たす ω の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro n hn`"
  intro n hn
  Hint (strict := true) "後者も ω に属し帰納段階から {P} を満たします。"
  Hint (hidden := true) (strict := true) "入力例　`exact ⟨TextII.omegaSucc {z} {s} {I} {n} {hn}.1, {hStep} {n} {hn}.1 {hn}.2⟩`"
  exact ⟨TextII.omegaSucc z s I n hn.1, hStep n hn.1 hn.2⟩

NewTheorem TextII.omegaPredicateSubset

Conclusion "
### 証明を振り返る
基底段階は P を満たす集合に 0 が入ること、帰納段階はその集合が後者で閉じることです。二つを合わせると帰納的集合が得られます。
"
