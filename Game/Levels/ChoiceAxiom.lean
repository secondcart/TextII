import Game.Levels.ChoiceAxiom.L01_ChoiceCondition
import Game.Levels.ChoiceAxiom.L02_SampleChoice
import Game.Levels.ChoiceAxiom.L03_NoChoiceWithEmpty
import Game.Levels.ChoiceAxiom.L04_EmptyFamily
import Game.Levels.ChoiceAxiom.L05_ChooseFromValid
import Game.Levels.ChoiceAxiom.L06_ChoiceExists
import Game.Levels.ChoiceAxiom.L07_IntoUnion
import Game.Levels.ChoiceAxiom.L08_UnionCodomain
import Game.Levels.ChoiceAxiom.L09_FiniteZero
import Game.Levels.ChoiceAxiom.L10_ConsValid
import Game.Levels.ChoiceAxiom.L11_FiniteStep
import Game.Levels.ChoiceAxiom.L12_FiniteChoice
import Game.Levels.ChoiceAxiom.L13_NatLeast
import Game.Levels.ChoiceAxiom.L14_Midpoint
import Game.Levels.ChoiceAxiom.L15_CountableChoice
import Game.Levels.ChoiceAxiom.L16_AdjacentChoice
import Game.Levels.ChoiceAxiom.L17_AdjacentInj
import Game.Levels.ChoiceAxiom.L18_IntNoLeast
import Game.Levels.ChoiceAxiom.L19_HalfPositive
import Game.Levels.ChoiceAxiom.L20_PositiveIntervalNoLeast
import Game.Levels.ChoiceAxiom.L21_UnitIntervalHalf
import Game.Levels.ChoiceAxiom.L22_UnitIntervalNotWellOrdered
import Game.Levels.ChoiceAxiom.L23_ProperThreeEmpty
import Game.Levels.ChoiceAxiom.L24_ChainComparable
import Game.Levels.ChoiceAxiom.L25_ChainMaximalUpper
import Game.Levels.ChoiceAxiom.L26_FiniteChainMaximal
import Game.Levels.ChoiceAxiom.L27_ProperChainBound
import Game.Levels.ChoiceAxiom.L28_ProperThreeMaximal
import Game.Levels.ChoiceAxiom.L29_LeastChoiceSpec
import Game.Levels.ChoiceAxiom.L30_LeastChoiceValid
import Game.Levels.ChoiceAxiom.L31_LeastUnique
import Game.Levels.ChoiceAxiom.L32_ChoiceFromLeast
import Game.Levels.ChoiceAxiom.L33_ZeroIdeal
import Game.Levels.ChoiceAxiom.L34_IdealUnionZero
import Game.Levels.ChoiceAxiom.L35_IdealUnionAdd
import Game.Levels.ChoiceAxiom.L36_IdealUnionMul
import Game.Levels.ChoiceAxiom.L37_IdealUnionNotOne
import Game.Levels.ChoiceAxiom.L38_ChainUnionProper
import Game.Levels.ChoiceAxiom.L39_IdealUnionBound
import Game.Levels.ChoiceAxiom.L40_NonChainUnion
import Game.Levels.ChoiceAxiom.L41_IdealChainBound
import Game.Levels.ChoiceAxiom.L42_MaximalIdeal

World "ChoiceAxiom"
Title "第24回　選択公理"
Introduction "
空でない集合が無限に並んでいます。どの集合にも元があると分かれば、すべての集合から一つずつ選ぶ関数を作れるでしょうか。

第19回で、有理数を分母ごとに並べるときに共通の規則を使いました。今度は、候補があるという情報だけで何が言えるかを調べます。有限個での帰納法、最小元を取る規則、一般の選択公理を比べましょう。

後半では、三元集合の真部分集合を例に Zorn の補題の使い方を学び、可換環の極大イデアルに応用します。別の例や反例を選んだ場合は、その先で入力例に対応するヒントが出ないことがあります。
"
Conclusion "
### 選択関数と空集合

選択関数は、すべての添字で `c i ∈ A i` を満たす関数です。候補が一か所でも空なら選べません。添字が空なら、条件を破る添字もなく、空の関数が使えます。

### 有限個から無限個へ

有限選択は一つずつ選んでつなぐ帰納法で証明できました。可算選択は、自然数のすべての添字で働く一つの関数を保証します。第15問では添字の型を限定しない一般の選択から導きました。中点や隣り合う二数の小さい方のように、選び方を式で書ける族もあります。

### 整列順序と最小元

整列順序では、どの非空部分集合にも最小元があります。反対称性からそれは一意です。すでに整列順序があれば、最小元を取る規則が使えます。整数や閉区間の通常の順序では、この規則が使えない部分集合を見つけました。

### 極大元と最大元

極大元の上には、それより真に大きい元がありません。最大元はすべての元以上です。鎖では二元を比較できるため、極大元があれば最大元です。族全体が鎖でなくても、どの鎖にも族の中で上界があれば、Zorn の補題で極大元が得られます。

### 真のイデアルの鎖

非空の鎖の合併には 0 が入り、二元を一つのイデアルに集めて足せます。環の元を掛けても閉じていて、1 は入りません。空の鎖には零イデアルを使いました。第28問の有限例は直接扱えますが、第42問では任意の非自明な可換環について極大イデアルを得るために Zorn の補題を使いました。

### 排中律と選択公理

第5・6・15・29問では、定義や定理を通じて `Classical.choose` を使いました。第13問は `Nat.find` に必要な所属の判定に古典論理を使い、第27・41問は `by_cases` で鎖の非空性について排中律を使いました。第28・42問で使った Zorn の補題は、ZF 上で選択公理と同値です。第28問は有限性だけでも解けます。第42問のように、すべての非自明な可換環に極大イデアルが存在すると保証する主張は、ZF 上で選択公理と同値になります。Lean のライブラリが使う公理と、一つの具体例で選び方を定めるのに必要な仮定は区別しましょう。

[第19回「可算集合」](../countablesets) の第54・56問で、分母ごとに選ぶ方法と共通の式を使う方法を比べ直せます。[第23回「ZFCの公理を眺める」](../zfcaxioms) の第33〜35問では、選ぶ対象の型が添字で変わる場合も扱います。
"
