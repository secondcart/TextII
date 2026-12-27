import Game.Levels.NaturalConstruction.L01_SuccMemSelf
import Game.Levels.NaturalConstruction.L02_SuccMemOld
import Game.Levels.NaturalConstruction.L03_MemOne
import Game.Levels.NaturalConstruction.L04_MemTwo
import Game.Levels.NaturalConstruction.L05_MemThree
import Game.Levels.NaturalConstruction.L06_OneMemTwo
import Game.Levels.NaturalConstruction.L07_OneSubsetTwo
import Game.Levels.NaturalConstruction.L08_FirstTwoMem
import Game.Levels.NaturalConstruction.L09_ThreeNotMember
import Game.Levels.NaturalConstruction.L10_FirstThreeNotInductive
import Game.Levels.NaturalConstruction.L11_InductiveCandidate
import Game.Levels.NaturalConstruction.L12_MemOmega
import Game.Levels.NaturalConstruction.L13_OmegaZero
import Game.Levels.NaturalConstruction.L14_OmegaSucc
import Game.Levels.NaturalConstruction.L15_OmegaInductive
import Game.Levels.NaturalConstruction.L16_OmegaSubsetI
import Game.Levels.NaturalConstruction.L17_InterInductive
import Game.Levels.NaturalConstruction.L18_InterSubset
import Game.Levels.NaturalConstruction.L19_OmegaMinimal
import Game.Levels.NaturalConstruction.L20_OmegaIndependent
import Game.Levels.NaturalConstruction.L21_OmegaInductionSet
import Game.Levels.NaturalConstruction.L22_PredicateSubset
import Game.Levels.NaturalConstruction.L23_PredicateInductive
import Game.Levels.NaturalConstruction.L24_OmegaInduction
import Game.Levels.NaturalConstruction.L25_MemberBase
import Game.Levels.NaturalConstruction.L26_MemberStep
import Game.Levels.NaturalConstruction.L27_OmegaMembers
import Game.Levels.NaturalConstruction.L28_AdjoinSubset
import Game.Levels.NaturalConstruction.L29_AdjoinInductive
import Game.Levels.NaturalConstruction.L30_PositiveInduction
import Game.Levels.NaturalConstruction.L31_NatEmpty
import Game.Levels.NaturalConstruction.L32_NatSuccessor
import Game.Levels.NaturalConstruction.L33_SuccNotZero
import Game.Levels.NaturalConstruction.L34_SuccEqualMem
import Game.Levels.NaturalConstruction.L35_SuccInjective
import Game.Levels.NaturalConstruction.L36_SuccFoundation
import Game.Levels.NaturalConstruction.L37_NatPeanoZero
import Game.Levels.NaturalConstruction.L38_NatPeanoInj
import Game.Levels.NaturalConstruction.L39_AddRecZero
import Game.Levels.NaturalConstruction.L40_AddRecSucc
import Game.Levels.NaturalConstruction.L41_TwoPlusTwo
import Game.Levels.NaturalConstruction.L42_AddEqZero
import Game.Levels.NaturalConstruction.L43_AddEqStep
import Game.Levels.NaturalConstruction.L44_AddEq

World "NaturalConstruction"
Title "第25回　自然数を集合から作る"
Introduction "
空集合から出発して、0、1、2、3 をどう作れるでしょうか。そこから先のすべての数について、数学的帰納法で証明できるのはなぜでしょうか。

第23回第21問の後者を繰り返し、0 とともにその先の数をすべて含む集合を調べます。候補がいくつもあるとき、共通する元だけを残すと、帰納法が成り立つ理由が見えてきます。

型 `U` の対象どうしの所属は `E x y`、対象を集めた Lean の集合への所属は `x ∈ I` と書きます。後半では所属を自然数の大小で読み直し、最後に Lean の `ℕ` 上で加法を作ります。
"
Conclusion "
### 空集合から後者へ

0 を空集合とし、`n` に `n` 自身を元として加えた集合を後者 `s(n) = n ∪ {n}` としました。こうして `1 = {0}`、`2 = {0, 1}`、`3 = {0, 1, 2}` が得られます。`1 ∈ 2` では 1 自身に、`1 ⊆ 2` では 1 の元に注目しました。

### 最小の帰納的集合 ω

0 を含み後者で閉じた集合 `I` の中で、帰納的な部分集合すべての共通部分を取りました。この ω も帰納的です。任意の帰納的集合 `K` に対し `I ∩ K` が候補になるので、ω は `K` に含まれます。したがって初期元と後者を固定すれば、どの帰納的集合から始めても同じ ω が得られます。

### 最小性から帰納法へ

ω のうち性質 `P` を満たす元を集めます。基底と帰納段階がそろえば、この集合は帰納的なので、最小性から ω を尽くします。これが第24問の帰納法です。第27問では自然数の元も自然数だと示し、第30問では 0 を補う工夫で 1 からの帰納法を得ました。

### Peano の性質と正則性

後者には必ず元があるので 0 にはなりません。異なる二元の後者が等しければ、二元は互いに属し合います。第35問は一般の型で `by_contra` による背理法に排中律を使い、こうした循環が起きなければ後者は単射だと示しました。第36問では対の公理と正則性公理から、第38問では自然数の `<` の性質から、循環を排除しました。

### 値を定める再帰と性質を示す帰納法

再帰では初期値と次の値の作り方を指定します。`TextII.addRec n k` では `n` から始めて後者を `k` 回取ります。第44問では Lean の `ℕ` についての帰納法で、この計算が通常の加法といつも一致することを証明しました。

[第26回「整数・有理数・実数の構成」](../numberconstruction) では、自然数の組から整数を作ります。第15回と第20回も前提です。
"
