import D0LF1OrdinaryShard0
import D0LF1OrdinaryShard1
import D0LF1OrdinaryShard2
import D0LF1OrdinaryShard3
import D0LF1OrdinaryShard4
import D0LF1OrdinaryShard5
import D0LF1OrdinaryShard6
import D0LF1OrdinaryShard7
import D0LF1OrdinaryShard8
import D0LF1OrdinaryShard9
import D0LF1OrdinaryShard10
import D0LF1OrdinaryShard11
import D0LF1OrdinaryShard12
import D0LF1OrdinaryShard13
import D0LF1OrdinaryShard14
import D0LF1OrdinaryShard15
import Raw139D0LF1ConditionalSpine
import F067RayComplete
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
open BB6Coverage
namespace BB6.Agent3D0LF1Aggregate

def audits : BB6.Agent3D0LF1Spine.Audits := fun i =>
  match i.val with
  | 0 => BB6.Agent3D0LF1Ordinary.tR0
  | 1 => BB6.Agent3D0LF1Ordinary.tR1
  | 2 => BB6.Agent3D0LF1Ordinary.tR2
  | 3 => BB6.Agent3D0LF1Ordinary.tR3
  | 4 => BB6.Agent3D0LF1Ordinary.tR4
  | 5 => BB6.Agent3D0LF1Ordinary.tR5
  | 6 => BB6.Agent3D0LF1Ordinary.tR6
  | 7 => BB6.Agent3D0LF1Ordinary.tR7
  | 8 => BB6.Agent3D0LF1Ordinary.tR8
  | 9 => BB6.Agent3D0LF1Ordinary.tR9
  | 10 => BB6.Agent3D0LF1Ordinary.tR10
  | 11 => BB6.Agent3D0LF1Ordinary.tR11
  | 12 => BB6.Agent3D0LF1Ordinary.tR12
  | 13 => BB6.Agent3D0LF1Ordinary.tR13
  | 14 => BB6.Agent3D0LF1Ordinary.tR14
  | 15 => BB6.Agent3D0LF1Ordinary.tR15
  | 16 => BB6.Agent3D0LF1Ordinary.tR16
  | 17 => BB6.Agent3D0LF1Ordinary.tR17
  | 18 => BB6.Agent3D0LF1Ordinary.tR18
  | 19 => BB6.Agent3D0LF1Ordinary.tR19
  | 20 => BB6.Agent3D0LF1Ordinary.tR20
  | 21 => BB6.Agent3D0LF1Ordinary.tR21
  | 22 => BB6.Agent3D0LF1Ordinary.tR22
  | 23 => BB6.Agent3D0LF1Ordinary.tR23
  | 24 => BB6.Agent3D0LF1Ordinary.tR24
  | 25 => BB6.Agent3D0LF1Ordinary.tR25
  | 26 => BB6.Agent3D0LF1Ordinary.tR26
  | 27 => BB6.Agent3D0LF1Ordinary.tR27
  | 28 => BB6.Agent3D0LF1Ordinary.tR28
  | 29 => BB6.Agent3D0LF1Ordinary.tR29
  | 30 => BB6.Agent3D0LF1Ordinary.tR30
  | 31 => BB6.Agent3D0LF1Ordinary.tR31
  | 32 => BB6.Agent3D0LF1Ordinary.tR32
  | 33 => BB6.Agent3D0LF1Ordinary.tR33
  | 34 => BB6.Agent3D0LF1Ordinary.tR34
  | 35 => BB6.Agent3D0LF1Ordinary.tR35
  | 36 => BB6.Agent3D0LF1Ordinary.tR36
  | 37 => BB6.Agent3D0LF1Ordinary.tR37
  | 38 => BB6.Agent3D0LF1Ordinary.tR38
  | 39 => BB6.Agent3D0LF1Ordinary.tR39
  | 40 => BB6.Agent3D0LF1Ordinary.tR40
  | 41 => BB6.Agent3D0LF1Ordinary.tR41
  | 42 => BB6.Agent3D0LF1Ordinary.tR42
  | 43 => BB6.Agent3D0LF1Ordinary.tR43
  | 44 => BB6.Agent3D0LF1Ordinary.tR44
  | 45 => BB6.Agent3D0LF1Ordinary.tR45
  | 46 => BB6.Agent3D0LF1Ordinary.tR46
  | 47 => BB6.Agent3D0LF1Ordinary.tR47
  | 48 => BB6.Agent3D0LF1Ordinary.tR48
  | 49 => BB6.Agent3D0LF1Ordinary.tR49
  | 50 => BB6.Agent3D0LF1Ordinary.tR50
  | 51 => BB6.Agent3D0LF1Ordinary.tR51
  | 52 => BB6.Agent3D0LF1Ordinary.tR52
  | 53 => BB6.Agent3D0LF1Ordinary.tR53
  | 54 => BB6.Agent3D0LF1Ordinary.tR54
  | 55 => BB6.Agent3D0LF1Ordinary.tR55
  | 56 => BB6.Agent3D0LF1Ordinary.tR56
  | 57 => BB6.Agent3D0LF1Ordinary.tR57
  | 58 => BB6.Agent3D0LF1Ordinary.tR58
  | 59 => BB6.Agent3D0LF1Ordinary.tR59
  | 60 => BB6.Agent3D0LF1Ordinary.tR60
  | 61 => BB6.Agent3D0LF1Ordinary.tR61
  | 62 => BB6.Agent3D0LF1Ordinary.tR62
  | 63 => BB6.Agent3D0LF1Ordinary.tR63
  | 64 => BB6.Agent3D0LF1Ordinary.tR64
  | 65 => BB6.Agent3D0LF1Ordinary.tR65
  | 66 => BB6.Agent3D0LF1Ordinary.tR66
  | 67 => BB6.Agent3D0LF1Ordinary.tR67
  | 68 => BB6.Agent3D0LF1Ordinary.tR68
  | 69 => BB6.Agent3D0LF1Ordinary.tR69
  | 70 => BB6.Agent3D0LF1Ordinary.tR70
  | 71 => BB6.Agent3D0LF1Ordinary.tR71
  | 72 => BB6.Agent3D0LF1Ordinary.tR72
  | 73 => BB6.Agent3D0LF1Ordinary.tR73
  | 74 => BB6.Agent3D0LF1Ordinary.tR74
  | 75 => BB6.Agent3D0LF1Ordinary.tR75
  | 76 => BB6.Agent3D0LF1Ordinary.tR76
  | 77 => BB6.Agent3D0LF1Ordinary.tR77
  | 78 => BB6.Agent3D0LF1Ordinary.tR78
  | 79 => BB6.Agent3D0LF1Ordinary.tR79
  | 80 => BB6.Agent3D0LF1Ordinary.tR80
  | 81 => BB6.Agent3D0LF1Ordinary.tR81
  | 82 => BB6.Agent3D0LF1Ordinary.tR82
  | 83 => BB6.Agent3D0LF1Ordinary.tR83
  | 84 => BB6.Agent3D0LF1Ordinary.tR84
  | 85 => BB6.Agent3D0LF1Ordinary.tR85
  | 86 => BB6.Agent3D0LF1Ordinary.tR86
  | 87 => BB6.Agent3D0LF1Ordinary.tR87
  | 88 => BB6.Agent3D0LF1Ordinary.tR88
  | 89 => BB6.Agent3D0LF1Ordinary.tR89
  | 90 => BB6.Agent3D0LF1Ordinary.tR90
  | 91 => BB6.Agent3D0LF1Ordinary.tR91
  | 92 => BB6.Agent3D0LF1Ordinary.tR92
  | 93 => BB6.Agent3D0LF1Ordinary.tR93
  | 94 => BB6.Agent3D0LF1Ordinary.tR94
  | 95 => BB6.Agent3D0LF1Ordinary.tR95
  | 96 => BB6.Agent3D0LF1Ordinary.tR96
  | 97 => BB6.Agent3D0LF1Ordinary.tR97
  | 98 => BB6.Agent3D0LF1Ordinary.tR98
  | 99 => BB6.Agent3D0LF1Ordinary.tR99
  | 100 => BB6.Agent3D0LF1Ordinary.tR100
  | 101 => BB6.Agent3D0LF1Ordinary.tR101
  | 102 => BB6.Agent3D0LF1Ordinary.tR102
  | 103 => BB6.Agent3D0LF1Ordinary.tR103
  | 104 => BB6.Agent3D0LF1Ordinary.tR104
  | 105 => BB6.Agent3D0LF1Ordinary.tR105
  | 106 => BB6.Agent3D0LF1Ordinary.tR106
  | 107 => BB6.Agent3D0LF1Ordinary.tR107
  | 108 => BB6.Agent3D0LF1Ordinary.tR108
  | 109 => BB6.Agent3D0LF1Ordinary.tR109
  | 110 => BB6.Agent3D0LF1Ordinary.tR110
  | 111 => BB6.Agent3D0LF1Ordinary.tR111
  | 112 => BB6.Agent3D0LF1Ordinary.tR112
  | 113 => BB6.Agent3D0LF1Ordinary.tR113
  | 114 => BB6.Agent3D0LF1Ordinary.tR114
  | 115 => BB6.Agent3D0LF1Ordinary.tR115
  | 116 => BB6.Agent3D0LF1Ordinary.tR116
  | 117 => BB6.Agent3D0LF1Ordinary.tR117
  | 118 => BB6.Agent3D0LF1Ordinary.tR118
  | 119 => BB6.Agent3D0LF1Ordinary.tR119
  | 120 => BB6.Agent3D0LF1Ordinary.tR120
  | 121 => BB6.Agent3D0LF1Ordinary.tR121
  | 122 => BB6.Agent3D0LF1Ordinary.tR122
  | 123 => BB6.Agent3D0LF1Ordinary.tR123
  | 124 => BB6.Agent3D0LF1Ordinary.tR124
  | 125 => BB6.Agent3D0LF1Ordinary.tR125
  | 126 => BB6.Agent3D0LF1Ordinary.tR126
  | 127 => BB6.Agent3D0LF1Ordinary.tR127
  | 128 => BB6.Agent3D0LF1Ordinary.tR128
  | 129 => BB6.Agent3D0LF1Ordinary.tR129
  | 130 => BB6.Agent3D0LF1Ordinary.tR130
  | 131 => BB6.Agent3D0LF1Ordinary.tR131
  | 132 => BB6.Agent3D0LF1Ordinary.tR132
  | 133 => BB6.Agent3D0LF1Ordinary.tR133
  | 134 => BB6.Agent3D0LF1Ordinary.tR134
  | 135 => BB6.Agent3D0LF1Ordinary.tR135
  | 136 => BB6.Agent3D0LF1Ordinary.tR136
  | 137 => BB6.Agent3D0LF1Ordinary.tR137
  | 138 => BB6.Agent3D0LF1Ordinary.tR138
  | 139 => BB6.Agent3D0LF1Ordinary.tR139
  | 140 => BB6.Agent3D0LF1Ordinary.tR140
  | 141 => BB6.Agent3D0LF1Ordinary.tR141
  | 142 => BB6.Agent3D0LF1Ordinary.tR142
  | 143 => BB6.Agent3D0LF1Ordinary.tR143
  | 144 => BB6.Agent3D0LF1Ordinary.tR144
  | 145 => BB6.Agent3D0LF1Ordinary.tR145
  | 146 => BB6.Agent3D0LF1Ordinary.tR146
  | 147 => BB6.Agent3D0LF1Ordinary.tR147
  | 148 => BB6.Agent3D0LF1Ordinary.tR148
  | 149 => BB6.Agent3D0LF1Ordinary.tR149
  | 150 => BB6.Agent3D0LF1Ordinary.tR150
  | 151 => BB6.Agent3D0LF1Ordinary.tR151
  | 152 => BB6.Agent3D0LF1Ordinary.tR152
  | 153 => BB6.Agent3D0LF1Ordinary.tR153
  | 154 => BB6.Agent3D0LF1Ordinary.tR154
  | 155 => BB6.Agent3D0LF1Ordinary.tR155
  | 156 => BB6.Agent3D0LF1Ordinary.tR156
  | 157 => BB6.Agent3D0LF1Ordinary.tR157
  | 158 => BB6.Agent3D0LF1Ordinary.tR158
  | 159 => BB6.Agent3D0LF1Ordinary.tR159
  | 160 => BB6.Agent3D0LF1Ordinary.tR160
  | 161 => BB6.Agent3D0LF1Ordinary.tR161
  | 162 => BB6.Agent3D0LF1Ordinary.tR162
  | 163 => BB6.Agent3D0LF1Ordinary.tR163
  | 164 => BB6.Agent3D0LF1Ordinary.tR164
  | 165 => BB6.Agent3D0LF1Ordinary.tR165
  | 166 => BB6.Agent3D0LF1Ordinary.tR166
  | 167 => BB6.Agent3D0LF1Ordinary.tR167
  | 168 => BB6.Agent3D0LF1Ordinary.tR168
  | 169 => BB6.Agent3D0LF1Ordinary.tR169
  | 170 => BB6.Agent3D0LF1Ordinary.tR170
  | 171 => BB6.Agent3D0LF1Ordinary.tR171
  | 172 => BB6.Agent3D0LF1Ordinary.tR172
  | 173 => BB6.Agent3D0LF1Ordinary.tR173
  | 174 => BB6.Agent3D0LF1Ordinary.tR174
  | 175 => BB6.Agent3D0LF1Ordinary.tR175
  | 176 => BB6.Agent3D0LF1Ordinary.tR176
  | 177 => BB6.Agent3D0LF1Ordinary.tR177
  | 178 => BB6.Agent3D0LF1Ordinary.tR178
  | 179 => BB6.Agent3D0LF1Ordinary.tR179
  | 180 => BB6.Agent3D0LF1Ordinary.tR180
  | 181 => BB6.Agent3D0LF1Ordinary.tR181
  | 182 => BB6.Agent3D0LF1Ordinary.tR182
  | 183 => BB6.Agent3D0LF1Ordinary.tR183
  | 184 => BB6.Agent3D0LF1Ordinary.tR184
  | 185 => BB6.Agent3D0LF1Ordinary.tR185
  | 186 => BB6.Agent3D0LF1Ordinary.tR186
  | 187 => BB6.Agent3D0LF1Ordinary.tR187
  | 188 => BB6.Agent3D0LF1Ordinary.tR188
  | 189 => BB6.Agent3D0LF1Ordinary.tR189
  | 190 => BB6.Agent3D0LF1Ordinary.tR190
  | 191 => BB6.Agent3D0LF1Ordinary.tR191
  | 192 => BB6.Agent3D0LF1Ordinary.tR192
  | 193 => BB6.Agent3D0LF1Ordinary.tR193
  | 194 => BB6.Agent3D0LF1Ordinary.tR194
  | 195 => BB6.Agent3D0LF1Ordinary.tR195
  | 196 => BB6.Agent3D0LF1Ordinary.tR196
  | 197 => BB6.Agent3D0LF1Ordinary.tR197
  | 198 => BB6.Agent3D0LF1Ordinary.tR198
  | 199 => BB6.Agent3D0LF1Ordinary.tR199
  | 200 => BB6.Agent3D0LF1Ordinary.tR200
  | 201 => BB6.Agent3D0LF1Ordinary.tR201
  | 202 => BB6.Agent3D0LF1Ordinary.tR202
  | 203 => BB6.Agent3D0LF1Ordinary.tR203
  | 204 => BB6.Agent3D0LF1Ordinary.tR204
  | _ => BB6.Agent3D0LF1Ordinary.tR205

theorem f067_table_eq :
    BB6.Agent3D0LF1Spine.pF067 = BB6.Agent3F067.ctr :=
  BB6.Agent31ThreeHole.tableOK_sound _ _ (by decide +kernel)

theorem safe3506 : BB6.Agent3D0LF1Spine.Safe3506 := by
  intro m hm
  have hm' : BB6Coverage.compatible BB6.Agent3F067.ctr m := by
    rw [← f067_table_eq]
    exact hm
  exact BB6.Agent3F067.f067_weighted_cover.sound m hm'


open BB6.Agent3D0LF1Spine BB6.Agent3D0LF1Ordinary
open BB6.Agent48PackedPrefix BB6.Agent3PackedAudit BB6.Agent3Raw139D0OneLFTarget
set_option maxHeartbeats 2000000

-- Each theorem transports one already-certified packed audit, without reducing it.
def auditOK (i : Fin 206) : Prop :=
  packedPrefixCheck finiteBound (regionTable i) (audits i) = true

private theorem intervalSingle (P : Fin 206 → Prop) (n : Nat) (hn : n < 206)
    (h : P ⟨n, hn⟩) : ∀ i : Fin 206, n ≤ i.val → i.val < n+1 → P i := by
  intro i hl hh
  have he : i = ⟨n, hn⟩ := Fin.ext (by change i.val = n; omega)
  exact he ▸ h

private theorem intervalSplit (P : Fin 206 → Prop) (lo mid hi : Nat)
    (hl : ∀ i : Fin 206, lo ≤ i.val → i.val < mid → P i)
    (hr : ∀ i : Fin 206, mid ≤ i.val → i.val < hi → P i) :
    ∀ i : Fin 206, lo ≤ i.val → i.val < hi → P i := by
  intro i hlo hhi
  by_cases h : i.val < mid
  · exact hl i hlo h
  · exact hr i (Nat.le_of_not_gt h) hhi

private theorem checkedR0 : auditOK (⟨0, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨0, by decide⟩ : Fin 206) = pR0 := rfl
  have ha : audits (⟨0, by decide⟩ : Fin 206) = tR0 := rfl
  rw [hp, ha]
  exact hR0

private theorem checkedR1 : auditOK (⟨1, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨1, by decide⟩ : Fin 206) = pR1 := rfl
  have ha : audits (⟨1, by decide⟩ : Fin 206) = tR1 := rfl
  rw [hp, ha]
  exact hR1

private theorem checkedR2 : auditOK (⟨2, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨2, by decide⟩ : Fin 206) = pR2 := rfl
  have ha : audits (⟨2, by decide⟩ : Fin 206) = tR2 := rfl
  rw [hp, ha]
  exact hR2

private theorem checkedR3 : auditOK (⟨3, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨3, by decide⟩ : Fin 206) = pR3 := rfl
  have ha : audits (⟨3, by decide⟩ : Fin 206) = tR3 := rfl
  rw [hp, ha]
  exact hR3

private theorem checkedR4 : auditOK (⟨4, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨4, by decide⟩ : Fin 206) = pR4 := rfl
  have ha : audits (⟨4, by decide⟩ : Fin 206) = tR4 := rfl
  rw [hp, ha]
  exact hR4

private theorem checkedR5 : auditOK (⟨5, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨5, by decide⟩ : Fin 206) = pR5 := rfl
  have ha : audits (⟨5, by decide⟩ : Fin 206) = tR5 := rfl
  rw [hp, ha]
  exact hR5

private theorem checkedR6 : auditOK (⟨6, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨6, by decide⟩ : Fin 206) = pR6 := rfl
  have ha : audits (⟨6, by decide⟩ : Fin 206) = tR6 := rfl
  rw [hp, ha]
  exact hR6

private theorem checkedR7 : auditOK (⟨7, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨7, by decide⟩ : Fin 206) = pR7 := rfl
  have ha : audits (⟨7, by decide⟩ : Fin 206) = tR7 := rfl
  rw [hp, ha]
  exact hR7

private theorem checkedR8 : auditOK (⟨8, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨8, by decide⟩ : Fin 206) = pR8 := rfl
  have ha : audits (⟨8, by decide⟩ : Fin 206) = tR8 := rfl
  rw [hp, ha]
  exact hR8

private theorem checkedR9 : auditOK (⟨9, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨9, by decide⟩ : Fin 206) = pR9 := rfl
  have ha : audits (⟨9, by decide⟩ : Fin 206) = tR9 := rfl
  rw [hp, ha]
  exact hR9

private theorem checkedR10 : auditOK (⟨10, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨10, by decide⟩ : Fin 206) = pR10 := rfl
  have ha : audits (⟨10, by decide⟩ : Fin 206) = tR10 := rfl
  rw [hp, ha]
  exact hR10

private theorem checkedR11 : auditOK (⟨11, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨11, by decide⟩ : Fin 206) = pR11 := rfl
  have ha : audits (⟨11, by decide⟩ : Fin 206) = tR11 := rfl
  rw [hp, ha]
  exact hR11

private theorem checkedR12 : auditOK (⟨12, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨12, by decide⟩ : Fin 206) = pR12 := rfl
  have ha : audits (⟨12, by decide⟩ : Fin 206) = tR12 := rfl
  rw [hp, ha]
  exact hR12

private theorem checkedR13 : auditOK (⟨13, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨13, by decide⟩ : Fin 206) = pR13 := rfl
  have ha : audits (⟨13, by decide⟩ : Fin 206) = tR13 := rfl
  rw [hp, ha]
  exact hR13

private theorem checkedR14 : auditOK (⟨14, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨14, by decide⟩ : Fin 206) = pR14 := rfl
  have ha : audits (⟨14, by decide⟩ : Fin 206) = tR14 := rfl
  rw [hp, ha]
  exact hR14

private theorem checkedR15 : auditOK (⟨15, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨15, by decide⟩ : Fin 206) = pR15 := rfl
  have ha : audits (⟨15, by decide⟩ : Fin 206) = tR15 := rfl
  rw [hp, ha]
  exact hR15

private theorem checkedR16 : auditOK (⟨16, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨16, by decide⟩ : Fin 206) = pR16 := rfl
  have ha : audits (⟨16, by decide⟩ : Fin 206) = tR16 := rfl
  rw [hp, ha]
  exact hR16

private theorem checkedR17 : auditOK (⟨17, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨17, by decide⟩ : Fin 206) = pR17 := rfl
  have ha : audits (⟨17, by decide⟩ : Fin 206) = tR17 := rfl
  rw [hp, ha]
  exact hR17

private theorem checkedR18 : auditOK (⟨18, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨18, by decide⟩ : Fin 206) = pR18 := rfl
  have ha : audits (⟨18, by decide⟩ : Fin 206) = tR18 := rfl
  rw [hp, ha]
  exact hR18

private theorem checkedR19 : auditOK (⟨19, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨19, by decide⟩ : Fin 206) = pR19 := rfl
  have ha : audits (⟨19, by decide⟩ : Fin 206) = tR19 := rfl
  rw [hp, ha]
  exact hR19

private theorem checkedR20 : auditOK (⟨20, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨20, by decide⟩ : Fin 206) = pR20 := rfl
  have ha : audits (⟨20, by decide⟩ : Fin 206) = tR20 := rfl
  rw [hp, ha]
  exact hR20

private theorem checkedR21 : auditOK (⟨21, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨21, by decide⟩ : Fin 206) = pR21 := rfl
  have ha : audits (⟨21, by decide⟩ : Fin 206) = tR21 := rfl
  rw [hp, ha]
  exact hR21

private theorem checkedR22 : auditOK (⟨22, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨22, by decide⟩ : Fin 206) = pR22 := rfl
  have ha : audits (⟨22, by decide⟩ : Fin 206) = tR22 := rfl
  rw [hp, ha]
  exact hR22

private theorem checkedR23 : auditOK (⟨23, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨23, by decide⟩ : Fin 206) = pR23 := rfl
  have ha : audits (⟨23, by decide⟩ : Fin 206) = tR23 := rfl
  rw [hp, ha]
  exact hR23

private theorem checkedR24 : auditOK (⟨24, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨24, by decide⟩ : Fin 206) = pR24 := rfl
  have ha : audits (⟨24, by decide⟩ : Fin 206) = tR24 := rfl
  rw [hp, ha]
  exact hR24

private theorem checkedR25 : auditOK (⟨25, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨25, by decide⟩ : Fin 206) = pR25 := rfl
  have ha : audits (⟨25, by decide⟩ : Fin 206) = tR25 := rfl
  rw [hp, ha]
  exact hR25

private theorem checkedR26 : auditOK (⟨26, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨26, by decide⟩ : Fin 206) = pR26 := rfl
  have ha : audits (⟨26, by decide⟩ : Fin 206) = tR26 := rfl
  rw [hp, ha]
  exact hR26

private theorem checkedR27 : auditOK (⟨27, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨27, by decide⟩ : Fin 206) = pR27 := rfl
  have ha : audits (⟨27, by decide⟩ : Fin 206) = tR27 := rfl
  rw [hp, ha]
  exact hR27

private theorem checkedR28 : auditOK (⟨28, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨28, by decide⟩ : Fin 206) = pR28 := rfl
  have ha : audits (⟨28, by decide⟩ : Fin 206) = tR28 := rfl
  rw [hp, ha]
  exact hR28

private theorem checkedR29 : auditOK (⟨29, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨29, by decide⟩ : Fin 206) = pR29 := rfl
  have ha : audits (⟨29, by decide⟩ : Fin 206) = tR29 := rfl
  rw [hp, ha]
  exact hR29

private theorem checkedR30 : auditOK (⟨30, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨30, by decide⟩ : Fin 206) = pR30 := rfl
  have ha : audits (⟨30, by decide⟩ : Fin 206) = tR30 := rfl
  rw [hp, ha]
  exact hR30

private theorem checkedR31 : auditOK (⟨31, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨31, by decide⟩ : Fin 206) = pR31 := rfl
  have ha : audits (⟨31, by decide⟩ : Fin 206) = tR31 := rfl
  rw [hp, ha]
  exact hR31

private theorem checkedR32 : auditOK (⟨32, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨32, by decide⟩ : Fin 206) = pR32 := rfl
  have ha : audits (⟨32, by decide⟩ : Fin 206) = tR32 := rfl
  rw [hp, ha]
  exact hR32

private theorem checkedR33 : auditOK (⟨33, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨33, by decide⟩ : Fin 206) = pR33 := rfl
  have ha : audits (⟨33, by decide⟩ : Fin 206) = tR33 := rfl
  rw [hp, ha]
  exact hR33

private theorem checkedR34 : auditOK (⟨34, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨34, by decide⟩ : Fin 206) = pR34 := rfl
  have ha : audits (⟨34, by decide⟩ : Fin 206) = tR34 := rfl
  rw [hp, ha]
  exact hR34

private theorem checkedR35 : auditOK (⟨35, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨35, by decide⟩ : Fin 206) = pR35 := rfl
  have ha : audits (⟨35, by decide⟩ : Fin 206) = tR35 := rfl
  rw [hp, ha]
  exact hR35

private theorem checkedR36 : auditOK (⟨36, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨36, by decide⟩ : Fin 206) = pR36 := rfl
  have ha : audits (⟨36, by decide⟩ : Fin 206) = tR36 := rfl
  rw [hp, ha]
  exact hR36

private theorem checkedR37 : auditOK (⟨37, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨37, by decide⟩ : Fin 206) = pR37 := rfl
  have ha : audits (⟨37, by decide⟩ : Fin 206) = tR37 := rfl
  rw [hp, ha]
  exact hR37

private theorem checkedR38 : auditOK (⟨38, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨38, by decide⟩ : Fin 206) = pR38 := rfl
  have ha : audits (⟨38, by decide⟩ : Fin 206) = tR38 := rfl
  rw [hp, ha]
  exact hR38

private theorem checkedR39 : auditOK (⟨39, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨39, by decide⟩ : Fin 206) = pR39 := rfl
  have ha : audits (⟨39, by decide⟩ : Fin 206) = tR39 := rfl
  rw [hp, ha]
  exact hR39

private theorem checkedR40 : auditOK (⟨40, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨40, by decide⟩ : Fin 206) = pR40 := rfl
  have ha : audits (⟨40, by decide⟩ : Fin 206) = tR40 := rfl
  rw [hp, ha]
  exact hR40

private theorem checkedR41 : auditOK (⟨41, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨41, by decide⟩ : Fin 206) = pR41 := rfl
  have ha : audits (⟨41, by decide⟩ : Fin 206) = tR41 := rfl
  rw [hp, ha]
  exact hR41

private theorem checkedR42 : auditOK (⟨42, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨42, by decide⟩ : Fin 206) = pR42 := rfl
  have ha : audits (⟨42, by decide⟩ : Fin 206) = tR42 := rfl
  rw [hp, ha]
  exact hR42

private theorem checkedR43 : auditOK (⟨43, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨43, by decide⟩ : Fin 206) = pR43 := rfl
  have ha : audits (⟨43, by decide⟩ : Fin 206) = tR43 := rfl
  rw [hp, ha]
  exact hR43

private theorem checkedR44 : auditOK (⟨44, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨44, by decide⟩ : Fin 206) = pR44 := rfl
  have ha : audits (⟨44, by decide⟩ : Fin 206) = tR44 := rfl
  rw [hp, ha]
  exact hR44

private theorem checkedR45 : auditOK (⟨45, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨45, by decide⟩ : Fin 206) = pR45 := rfl
  have ha : audits (⟨45, by decide⟩ : Fin 206) = tR45 := rfl
  rw [hp, ha]
  exact hR45

private theorem checkedR46 : auditOK (⟨46, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨46, by decide⟩ : Fin 206) = pR46 := rfl
  have ha : audits (⟨46, by decide⟩ : Fin 206) = tR46 := rfl
  rw [hp, ha]
  exact hR46

private theorem checkedR47 : auditOK (⟨47, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨47, by decide⟩ : Fin 206) = pR47 := rfl
  have ha : audits (⟨47, by decide⟩ : Fin 206) = tR47 := rfl
  rw [hp, ha]
  exact hR47

private theorem checkedR48 : auditOK (⟨48, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨48, by decide⟩ : Fin 206) = pR48 := rfl
  have ha : audits (⟨48, by decide⟩ : Fin 206) = tR48 := rfl
  rw [hp, ha]
  exact hR48

private theorem checkedR49 : auditOK (⟨49, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨49, by decide⟩ : Fin 206) = pR49 := rfl
  have ha : audits (⟨49, by decide⟩ : Fin 206) = tR49 := rfl
  rw [hp, ha]
  exact hR49

private theorem checkedR50 : auditOK (⟨50, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨50, by decide⟩ : Fin 206) = pR50 := rfl
  have ha : audits (⟨50, by decide⟩ : Fin 206) = tR50 := rfl
  rw [hp, ha]
  exact hR50

private theorem checkedR51 : auditOK (⟨51, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨51, by decide⟩ : Fin 206) = pR51 := rfl
  have ha : audits (⟨51, by decide⟩ : Fin 206) = tR51 := rfl
  rw [hp, ha]
  exact hR51

private theorem checkedR52 : auditOK (⟨52, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨52, by decide⟩ : Fin 206) = pR52 := rfl
  have ha : audits (⟨52, by decide⟩ : Fin 206) = tR52 := rfl
  rw [hp, ha]
  exact hR52

private theorem checkedR53 : auditOK (⟨53, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨53, by decide⟩ : Fin 206) = pR53 := rfl
  have ha : audits (⟨53, by decide⟩ : Fin 206) = tR53 := rfl
  rw [hp, ha]
  exact hR53

private theorem checkedR54 : auditOK (⟨54, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨54, by decide⟩ : Fin 206) = pR54 := rfl
  have ha : audits (⟨54, by decide⟩ : Fin 206) = tR54 := rfl
  rw [hp, ha]
  exact hR54

private theorem checkedR55 : auditOK (⟨55, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨55, by decide⟩ : Fin 206) = pR55 := rfl
  have ha : audits (⟨55, by decide⟩ : Fin 206) = tR55 := rfl
  rw [hp, ha]
  exact hR55

private theorem checkedR56 : auditOK (⟨56, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨56, by decide⟩ : Fin 206) = pR56 := rfl
  have ha : audits (⟨56, by decide⟩ : Fin 206) = tR56 := rfl
  rw [hp, ha]
  exact hR56

private theorem checkedR57 : auditOK (⟨57, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨57, by decide⟩ : Fin 206) = pR57 := rfl
  have ha : audits (⟨57, by decide⟩ : Fin 206) = tR57 := rfl
  rw [hp, ha]
  exact hR57

private theorem checkedR58 : auditOK (⟨58, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨58, by decide⟩ : Fin 206) = pR58 := rfl
  have ha : audits (⟨58, by decide⟩ : Fin 206) = tR58 := rfl
  rw [hp, ha]
  exact hR58

private theorem checkedR59 : auditOK (⟨59, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨59, by decide⟩ : Fin 206) = pR59 := rfl
  have ha : audits (⟨59, by decide⟩ : Fin 206) = tR59 := rfl
  rw [hp, ha]
  exact hR59

private theorem checkedR60 : auditOK (⟨60, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨60, by decide⟩ : Fin 206) = pR60 := rfl
  have ha : audits (⟨60, by decide⟩ : Fin 206) = tR60 := rfl
  rw [hp, ha]
  exact hR60

private theorem checkedR61 : auditOK (⟨61, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨61, by decide⟩ : Fin 206) = pR61 := rfl
  have ha : audits (⟨61, by decide⟩ : Fin 206) = tR61 := rfl
  rw [hp, ha]
  exact hR61

private theorem checkedR62 : auditOK (⟨62, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨62, by decide⟩ : Fin 206) = pR62 := rfl
  have ha : audits (⟨62, by decide⟩ : Fin 206) = tR62 := rfl
  rw [hp, ha]
  exact hR62

private theorem checkedR63 : auditOK (⟨63, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨63, by decide⟩ : Fin 206) = pR63 := rfl
  have ha : audits (⟨63, by decide⟩ : Fin 206) = tR63 := rfl
  rw [hp, ha]
  exact hR63

private theorem checkedR64 : auditOK (⟨64, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨64, by decide⟩ : Fin 206) = pR64 := rfl
  have ha : audits (⟨64, by decide⟩ : Fin 206) = tR64 := rfl
  rw [hp, ha]
  exact hR64

private theorem checkedR65 : auditOK (⟨65, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨65, by decide⟩ : Fin 206) = pR65 := rfl
  have ha : audits (⟨65, by decide⟩ : Fin 206) = tR65 := rfl
  rw [hp, ha]
  exact hR65

private theorem checkedR66 : auditOK (⟨66, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨66, by decide⟩ : Fin 206) = pR66 := rfl
  have ha : audits (⟨66, by decide⟩ : Fin 206) = tR66 := rfl
  rw [hp, ha]
  exact hR66

private theorem checkedR67 : auditOK (⟨67, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨67, by decide⟩ : Fin 206) = pR67 := rfl
  have ha : audits (⟨67, by decide⟩ : Fin 206) = tR67 := rfl
  rw [hp, ha]
  exact hR67

private theorem checkedR68 : auditOK (⟨68, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨68, by decide⟩ : Fin 206) = pR68 := rfl
  have ha : audits (⟨68, by decide⟩ : Fin 206) = tR68 := rfl
  rw [hp, ha]
  exact hR68

private theorem checkedR69 : auditOK (⟨69, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨69, by decide⟩ : Fin 206) = pR69 := rfl
  have ha : audits (⟨69, by decide⟩ : Fin 206) = tR69 := rfl
  rw [hp, ha]
  exact hR69

private theorem checkedR70 : auditOK (⟨70, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨70, by decide⟩ : Fin 206) = pR70 := rfl
  have ha : audits (⟨70, by decide⟩ : Fin 206) = tR70 := rfl
  rw [hp, ha]
  exact hR70

private theorem checkedR71 : auditOK (⟨71, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨71, by decide⟩ : Fin 206) = pR71 := rfl
  have ha : audits (⟨71, by decide⟩ : Fin 206) = tR71 := rfl
  rw [hp, ha]
  exact hR71

private theorem checkedR72 : auditOK (⟨72, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨72, by decide⟩ : Fin 206) = pR72 := rfl
  have ha : audits (⟨72, by decide⟩ : Fin 206) = tR72 := rfl
  rw [hp, ha]
  exact hR72

private theorem checkedR73 : auditOK (⟨73, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨73, by decide⟩ : Fin 206) = pR73 := rfl
  have ha : audits (⟨73, by decide⟩ : Fin 206) = tR73 := rfl
  rw [hp, ha]
  exact hR73

private theorem checkedR74 : auditOK (⟨74, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨74, by decide⟩ : Fin 206) = pR74 := rfl
  have ha : audits (⟨74, by decide⟩ : Fin 206) = tR74 := rfl
  rw [hp, ha]
  exact hR74

private theorem checkedR75 : auditOK (⟨75, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨75, by decide⟩ : Fin 206) = pR75 := rfl
  have ha : audits (⟨75, by decide⟩ : Fin 206) = tR75 := rfl
  rw [hp, ha]
  exact hR75

private theorem checkedR76 : auditOK (⟨76, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨76, by decide⟩ : Fin 206) = pR76 := rfl
  have ha : audits (⟨76, by decide⟩ : Fin 206) = tR76 := rfl
  rw [hp, ha]
  exact hR76

private theorem checkedR77 : auditOK (⟨77, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨77, by decide⟩ : Fin 206) = pR77 := rfl
  have ha : audits (⟨77, by decide⟩ : Fin 206) = tR77 := rfl
  rw [hp, ha]
  exact hR77

private theorem checkedR78 : auditOK (⟨78, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨78, by decide⟩ : Fin 206) = pR78 := rfl
  have ha : audits (⟨78, by decide⟩ : Fin 206) = tR78 := rfl
  rw [hp, ha]
  exact hR78

private theorem checkedR79 : auditOK (⟨79, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨79, by decide⟩ : Fin 206) = pR79 := rfl
  have ha : audits (⟨79, by decide⟩ : Fin 206) = tR79 := rfl
  rw [hp, ha]
  exact hR79

private theorem checkedR80 : auditOK (⟨80, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨80, by decide⟩ : Fin 206) = pR80 := rfl
  have ha : audits (⟨80, by decide⟩ : Fin 206) = tR80 := rfl
  rw [hp, ha]
  exact hR80

private theorem checkedR81 : auditOK (⟨81, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨81, by decide⟩ : Fin 206) = pR81 := rfl
  have ha : audits (⟨81, by decide⟩ : Fin 206) = tR81 := rfl
  rw [hp, ha]
  exact hR81

private theorem checkedR82 : auditOK (⟨82, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨82, by decide⟩ : Fin 206) = pR82 := rfl
  have ha : audits (⟨82, by decide⟩ : Fin 206) = tR82 := rfl
  rw [hp, ha]
  exact hR82

private theorem checkedR83 : auditOK (⟨83, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨83, by decide⟩ : Fin 206) = pR83 := rfl
  have ha : audits (⟨83, by decide⟩ : Fin 206) = tR83 := rfl
  rw [hp, ha]
  exact hR83

private theorem checkedR84 : auditOK (⟨84, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨84, by decide⟩ : Fin 206) = pR84 := rfl
  have ha : audits (⟨84, by decide⟩ : Fin 206) = tR84 := rfl
  rw [hp, ha]
  exact hR84

private theorem checkedR85 : auditOK (⟨85, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨85, by decide⟩ : Fin 206) = pR85 := rfl
  have ha : audits (⟨85, by decide⟩ : Fin 206) = tR85 := rfl
  rw [hp, ha]
  exact hR85

private theorem checkedR86 : auditOK (⟨86, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨86, by decide⟩ : Fin 206) = pR86 := rfl
  have ha : audits (⟨86, by decide⟩ : Fin 206) = tR86 := rfl
  rw [hp, ha]
  exact hR86

private theorem checkedR87 : auditOK (⟨87, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨87, by decide⟩ : Fin 206) = pR87 := rfl
  have ha : audits (⟨87, by decide⟩ : Fin 206) = tR87 := rfl
  rw [hp, ha]
  exact hR87

private theorem checkedR88 : auditOK (⟨88, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨88, by decide⟩ : Fin 206) = pR88 := rfl
  have ha : audits (⟨88, by decide⟩ : Fin 206) = tR88 := rfl
  rw [hp, ha]
  exact hR88

private theorem checkedR89 : auditOK (⟨89, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨89, by decide⟩ : Fin 206) = pR89 := rfl
  have ha : audits (⟨89, by decide⟩ : Fin 206) = tR89 := rfl
  rw [hp, ha]
  exact hR89

private theorem checkedR90 : auditOK (⟨90, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨90, by decide⟩ : Fin 206) = pR90 := rfl
  have ha : audits (⟨90, by decide⟩ : Fin 206) = tR90 := rfl
  rw [hp, ha]
  exact hR90

private theorem checkedR91 : auditOK (⟨91, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨91, by decide⟩ : Fin 206) = pR91 := rfl
  have ha : audits (⟨91, by decide⟩ : Fin 206) = tR91 := rfl
  rw [hp, ha]
  exact hR91

private theorem checkedR92 : auditOK (⟨92, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨92, by decide⟩ : Fin 206) = pR92 := rfl
  have ha : audits (⟨92, by decide⟩ : Fin 206) = tR92 := rfl
  rw [hp, ha]
  exact hR92

private theorem checkedR93 : auditOK (⟨93, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨93, by decide⟩ : Fin 206) = pR93 := rfl
  have ha : audits (⟨93, by decide⟩ : Fin 206) = tR93 := rfl
  rw [hp, ha]
  exact hR93

private theorem checkedR94 : auditOK (⟨94, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨94, by decide⟩ : Fin 206) = pR94 := rfl
  have ha : audits (⟨94, by decide⟩ : Fin 206) = tR94 := rfl
  rw [hp, ha]
  exact hR94

private theorem checkedR95 : auditOK (⟨95, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨95, by decide⟩ : Fin 206) = pR95 := rfl
  have ha : audits (⟨95, by decide⟩ : Fin 206) = tR95 := rfl
  rw [hp, ha]
  exact hR95

private theorem checkedR96 : auditOK (⟨96, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨96, by decide⟩ : Fin 206) = pR96 := rfl
  have ha : audits (⟨96, by decide⟩ : Fin 206) = tR96 := rfl
  rw [hp, ha]
  exact hR96

private theorem checkedR97 : auditOK (⟨97, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨97, by decide⟩ : Fin 206) = pR97 := rfl
  have ha : audits (⟨97, by decide⟩ : Fin 206) = tR97 := rfl
  rw [hp, ha]
  exact hR97

private theorem checkedR98 : auditOK (⟨98, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨98, by decide⟩ : Fin 206) = pR98 := rfl
  have ha : audits (⟨98, by decide⟩ : Fin 206) = tR98 := rfl
  rw [hp, ha]
  exact hR98

private theorem checkedR99 : auditOK (⟨99, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨99, by decide⟩ : Fin 206) = pR99 := rfl
  have ha : audits (⟨99, by decide⟩ : Fin 206) = tR99 := rfl
  rw [hp, ha]
  exact hR99

private theorem checkedR100 : auditOK (⟨100, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨100, by decide⟩ : Fin 206) = pR100 := rfl
  have ha : audits (⟨100, by decide⟩ : Fin 206) = tR100 := rfl
  rw [hp, ha]
  exact hR100

private theorem checkedR101 : auditOK (⟨101, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨101, by decide⟩ : Fin 206) = pR101 := rfl
  have ha : audits (⟨101, by decide⟩ : Fin 206) = tR101 := rfl
  rw [hp, ha]
  exact hR101

private theorem checkedR102 : auditOK (⟨102, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨102, by decide⟩ : Fin 206) = pR102 := rfl
  have ha : audits (⟨102, by decide⟩ : Fin 206) = tR102 := rfl
  rw [hp, ha]
  exact hR102

private theorem checkedR103 : auditOK (⟨103, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨103, by decide⟩ : Fin 206) = pR103 := rfl
  have ha : audits (⟨103, by decide⟩ : Fin 206) = tR103 := rfl
  rw [hp, ha]
  exact hR103

private theorem checkedR104 : auditOK (⟨104, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨104, by decide⟩ : Fin 206) = pR104 := rfl
  have ha : audits (⟨104, by decide⟩ : Fin 206) = tR104 := rfl
  rw [hp, ha]
  exact hR104

private theorem checkedR105 : auditOK (⟨105, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨105, by decide⟩ : Fin 206) = pR105 := rfl
  have ha : audits (⟨105, by decide⟩ : Fin 206) = tR105 := rfl
  rw [hp, ha]
  exact hR105

private theorem checkedR106 : auditOK (⟨106, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨106, by decide⟩ : Fin 206) = pR106 := rfl
  have ha : audits (⟨106, by decide⟩ : Fin 206) = tR106 := rfl
  rw [hp, ha]
  exact hR106

private theorem checkedR107 : auditOK (⟨107, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨107, by decide⟩ : Fin 206) = pR107 := rfl
  have ha : audits (⟨107, by decide⟩ : Fin 206) = tR107 := rfl
  rw [hp, ha]
  exact hR107

private theorem checkedR108 : auditOK (⟨108, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨108, by decide⟩ : Fin 206) = pR108 := rfl
  have ha : audits (⟨108, by decide⟩ : Fin 206) = tR108 := rfl
  rw [hp, ha]
  exact hR108

private theorem checkedR109 : auditOK (⟨109, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨109, by decide⟩ : Fin 206) = pR109 := rfl
  have ha : audits (⟨109, by decide⟩ : Fin 206) = tR109 := rfl
  rw [hp, ha]
  exact hR109

private theorem checkedR110 : auditOK (⟨110, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨110, by decide⟩ : Fin 206) = pR110 := rfl
  have ha : audits (⟨110, by decide⟩ : Fin 206) = tR110 := rfl
  rw [hp, ha]
  exact hR110

private theorem checkedR111 : auditOK (⟨111, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨111, by decide⟩ : Fin 206) = pR111 := rfl
  have ha : audits (⟨111, by decide⟩ : Fin 206) = tR111 := rfl
  rw [hp, ha]
  exact hR111

private theorem checkedR112 : auditOK (⟨112, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨112, by decide⟩ : Fin 206) = pR112 := rfl
  have ha : audits (⟨112, by decide⟩ : Fin 206) = tR112 := rfl
  rw [hp, ha]
  exact hR112

private theorem checkedR113 : auditOK (⟨113, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨113, by decide⟩ : Fin 206) = pR113 := rfl
  have ha : audits (⟨113, by decide⟩ : Fin 206) = tR113 := rfl
  rw [hp, ha]
  exact hR113

private theorem checkedR114 : auditOK (⟨114, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨114, by decide⟩ : Fin 206) = pR114 := rfl
  have ha : audits (⟨114, by decide⟩ : Fin 206) = tR114 := rfl
  rw [hp, ha]
  exact hR114

private theorem checkedR115 : auditOK (⟨115, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨115, by decide⟩ : Fin 206) = pR115 := rfl
  have ha : audits (⟨115, by decide⟩ : Fin 206) = tR115 := rfl
  rw [hp, ha]
  exact hR115

private theorem checkedR116 : auditOK (⟨116, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨116, by decide⟩ : Fin 206) = pR116 := rfl
  have ha : audits (⟨116, by decide⟩ : Fin 206) = tR116 := rfl
  rw [hp, ha]
  exact hR116

private theorem checkedR117 : auditOK (⟨117, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨117, by decide⟩ : Fin 206) = pR117 := rfl
  have ha : audits (⟨117, by decide⟩ : Fin 206) = tR117 := rfl
  rw [hp, ha]
  exact hR117

private theorem checkedR118 : auditOK (⟨118, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨118, by decide⟩ : Fin 206) = pR118 := rfl
  have ha : audits (⟨118, by decide⟩ : Fin 206) = tR118 := rfl
  rw [hp, ha]
  exact hR118

private theorem checkedR119 : auditOK (⟨119, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨119, by decide⟩ : Fin 206) = pR119 := rfl
  have ha : audits (⟨119, by decide⟩ : Fin 206) = tR119 := rfl
  rw [hp, ha]
  exact hR119

private theorem checkedR120 : auditOK (⟨120, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨120, by decide⟩ : Fin 206) = pR120 := rfl
  have ha : audits (⟨120, by decide⟩ : Fin 206) = tR120 := rfl
  rw [hp, ha]
  exact hR120

private theorem checkedR121 : auditOK (⟨121, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨121, by decide⟩ : Fin 206) = pR121 := rfl
  have ha : audits (⟨121, by decide⟩ : Fin 206) = tR121 := rfl
  rw [hp, ha]
  exact hR121

private theorem checkedR122 : auditOK (⟨122, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨122, by decide⟩ : Fin 206) = pR122 := rfl
  have ha : audits (⟨122, by decide⟩ : Fin 206) = tR122 := rfl
  rw [hp, ha]
  exact hR122

private theorem checkedR123 : auditOK (⟨123, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨123, by decide⟩ : Fin 206) = pR123 := rfl
  have ha : audits (⟨123, by decide⟩ : Fin 206) = tR123 := rfl
  rw [hp, ha]
  exact hR123

private theorem checkedR124 : auditOK (⟨124, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨124, by decide⟩ : Fin 206) = pR124 := rfl
  have ha : audits (⟨124, by decide⟩ : Fin 206) = tR124 := rfl
  rw [hp, ha]
  exact hR124

private theorem checkedR125 : auditOK (⟨125, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨125, by decide⟩ : Fin 206) = pR125 := rfl
  have ha : audits (⟨125, by decide⟩ : Fin 206) = tR125 := rfl
  rw [hp, ha]
  exact hR125

private theorem checkedR126 : auditOK (⟨126, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨126, by decide⟩ : Fin 206) = pR126 := rfl
  have ha : audits (⟨126, by decide⟩ : Fin 206) = tR126 := rfl
  rw [hp, ha]
  exact hR126

private theorem checkedR127 : auditOK (⟨127, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨127, by decide⟩ : Fin 206) = pR127 := rfl
  have ha : audits (⟨127, by decide⟩ : Fin 206) = tR127 := rfl
  rw [hp, ha]
  exact hR127

private theorem checkedR128 : auditOK (⟨128, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨128, by decide⟩ : Fin 206) = pR128 := rfl
  have ha : audits (⟨128, by decide⟩ : Fin 206) = tR128 := rfl
  rw [hp, ha]
  exact hR128

private theorem checkedR129 : auditOK (⟨129, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨129, by decide⟩ : Fin 206) = pR129 := rfl
  have ha : audits (⟨129, by decide⟩ : Fin 206) = tR129 := rfl
  rw [hp, ha]
  exact hR129

private theorem checkedR130 : auditOK (⟨130, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨130, by decide⟩ : Fin 206) = pR130 := rfl
  have ha : audits (⟨130, by decide⟩ : Fin 206) = tR130 := rfl
  rw [hp, ha]
  exact hR130

private theorem checkedR131 : auditOK (⟨131, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨131, by decide⟩ : Fin 206) = pR131 := rfl
  have ha : audits (⟨131, by decide⟩ : Fin 206) = tR131 := rfl
  rw [hp, ha]
  exact hR131

private theorem checkedR132 : auditOK (⟨132, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨132, by decide⟩ : Fin 206) = pR132 := rfl
  have ha : audits (⟨132, by decide⟩ : Fin 206) = tR132 := rfl
  rw [hp, ha]
  exact hR132

private theorem checkedR133 : auditOK (⟨133, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨133, by decide⟩ : Fin 206) = pR133 := rfl
  have ha : audits (⟨133, by decide⟩ : Fin 206) = tR133 := rfl
  rw [hp, ha]
  exact hR133

private theorem checkedR134 : auditOK (⟨134, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨134, by decide⟩ : Fin 206) = pR134 := rfl
  have ha : audits (⟨134, by decide⟩ : Fin 206) = tR134 := rfl
  rw [hp, ha]
  exact hR134

private theorem checkedR135 : auditOK (⟨135, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨135, by decide⟩ : Fin 206) = pR135 := rfl
  have ha : audits (⟨135, by decide⟩ : Fin 206) = tR135 := rfl
  rw [hp, ha]
  exact hR135

private theorem checkedR136 : auditOK (⟨136, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨136, by decide⟩ : Fin 206) = pR136 := rfl
  have ha : audits (⟨136, by decide⟩ : Fin 206) = tR136 := rfl
  rw [hp, ha]
  exact hR136

private theorem checkedR137 : auditOK (⟨137, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨137, by decide⟩ : Fin 206) = pR137 := rfl
  have ha : audits (⟨137, by decide⟩ : Fin 206) = tR137 := rfl
  rw [hp, ha]
  exact hR137

private theorem checkedR138 : auditOK (⟨138, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨138, by decide⟩ : Fin 206) = pR138 := rfl
  have ha : audits (⟨138, by decide⟩ : Fin 206) = tR138 := rfl
  rw [hp, ha]
  exact hR138

private theorem checkedR139 : auditOK (⟨139, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨139, by decide⟩ : Fin 206) = pR139 := rfl
  have ha : audits (⟨139, by decide⟩ : Fin 206) = tR139 := rfl
  rw [hp, ha]
  exact hR139

private theorem checkedR140 : auditOK (⟨140, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨140, by decide⟩ : Fin 206) = pR140 := rfl
  have ha : audits (⟨140, by decide⟩ : Fin 206) = tR140 := rfl
  rw [hp, ha]
  exact hR140

private theorem checkedR141 : auditOK (⟨141, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨141, by decide⟩ : Fin 206) = pR141 := rfl
  have ha : audits (⟨141, by decide⟩ : Fin 206) = tR141 := rfl
  rw [hp, ha]
  exact hR141

private theorem checkedR142 : auditOK (⟨142, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨142, by decide⟩ : Fin 206) = pR142 := rfl
  have ha : audits (⟨142, by decide⟩ : Fin 206) = tR142 := rfl
  rw [hp, ha]
  exact hR142

private theorem checkedR143 : auditOK (⟨143, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨143, by decide⟩ : Fin 206) = pR143 := rfl
  have ha : audits (⟨143, by decide⟩ : Fin 206) = tR143 := rfl
  rw [hp, ha]
  exact hR143

private theorem checkedR144 : auditOK (⟨144, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨144, by decide⟩ : Fin 206) = pR144 := rfl
  have ha : audits (⟨144, by decide⟩ : Fin 206) = tR144 := rfl
  rw [hp, ha]
  exact hR144

private theorem checkedR145 : auditOK (⟨145, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨145, by decide⟩ : Fin 206) = pR145 := rfl
  have ha : audits (⟨145, by decide⟩ : Fin 206) = tR145 := rfl
  rw [hp, ha]
  exact hR145

private theorem checkedR146 : auditOK (⟨146, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨146, by decide⟩ : Fin 206) = pR146 := rfl
  have ha : audits (⟨146, by decide⟩ : Fin 206) = tR146 := rfl
  rw [hp, ha]
  exact hR146

private theorem checkedR147 : auditOK (⟨147, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨147, by decide⟩ : Fin 206) = pR147 := rfl
  have ha : audits (⟨147, by decide⟩ : Fin 206) = tR147 := rfl
  rw [hp, ha]
  exact hR147

private theorem checkedR148 : auditOK (⟨148, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨148, by decide⟩ : Fin 206) = pR148 := rfl
  have ha : audits (⟨148, by decide⟩ : Fin 206) = tR148 := rfl
  rw [hp, ha]
  exact hR148

private theorem checkedR149 : auditOK (⟨149, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨149, by decide⟩ : Fin 206) = pR149 := rfl
  have ha : audits (⟨149, by decide⟩ : Fin 206) = tR149 := rfl
  rw [hp, ha]
  exact hR149

private theorem checkedR150 : auditOK (⟨150, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨150, by decide⟩ : Fin 206) = pR150 := rfl
  have ha : audits (⟨150, by decide⟩ : Fin 206) = tR150 := rfl
  rw [hp, ha]
  exact hR150

private theorem checkedR151 : auditOK (⟨151, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨151, by decide⟩ : Fin 206) = pR151 := rfl
  have ha : audits (⟨151, by decide⟩ : Fin 206) = tR151 := rfl
  rw [hp, ha]
  exact hR151

private theorem checkedR152 : auditOK (⟨152, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨152, by decide⟩ : Fin 206) = pR152 := rfl
  have ha : audits (⟨152, by decide⟩ : Fin 206) = tR152 := rfl
  rw [hp, ha]
  exact hR152

private theorem checkedR153 : auditOK (⟨153, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨153, by decide⟩ : Fin 206) = pR153 := rfl
  have ha : audits (⟨153, by decide⟩ : Fin 206) = tR153 := rfl
  rw [hp, ha]
  exact hR153

private theorem checkedR154 : auditOK (⟨154, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨154, by decide⟩ : Fin 206) = pR154 := rfl
  have ha : audits (⟨154, by decide⟩ : Fin 206) = tR154 := rfl
  rw [hp, ha]
  exact hR154

private theorem checkedR155 : auditOK (⟨155, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨155, by decide⟩ : Fin 206) = pR155 := rfl
  have ha : audits (⟨155, by decide⟩ : Fin 206) = tR155 := rfl
  rw [hp, ha]
  exact hR155

private theorem checkedR156 : auditOK (⟨156, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨156, by decide⟩ : Fin 206) = pR156 := rfl
  have ha : audits (⟨156, by decide⟩ : Fin 206) = tR156 := rfl
  rw [hp, ha]
  exact hR156

private theorem checkedR157 : auditOK (⟨157, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨157, by decide⟩ : Fin 206) = pR157 := rfl
  have ha : audits (⟨157, by decide⟩ : Fin 206) = tR157 := rfl
  rw [hp, ha]
  exact hR157

private theorem checkedR158 : auditOK (⟨158, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨158, by decide⟩ : Fin 206) = pR158 := rfl
  have ha : audits (⟨158, by decide⟩ : Fin 206) = tR158 := rfl
  rw [hp, ha]
  exact hR158

private theorem checkedR159 : auditOK (⟨159, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨159, by decide⟩ : Fin 206) = pR159 := rfl
  have ha : audits (⟨159, by decide⟩ : Fin 206) = tR159 := rfl
  rw [hp, ha]
  exact hR159

private theorem checkedR160 : auditOK (⟨160, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨160, by decide⟩ : Fin 206) = pR160 := rfl
  have ha : audits (⟨160, by decide⟩ : Fin 206) = tR160 := rfl
  rw [hp, ha]
  exact hR160

private theorem checkedR161 : auditOK (⟨161, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨161, by decide⟩ : Fin 206) = pR161 := rfl
  have ha : audits (⟨161, by decide⟩ : Fin 206) = tR161 := rfl
  rw [hp, ha]
  exact hR161

private theorem checkedR162 : auditOK (⟨162, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨162, by decide⟩ : Fin 206) = pR162 := rfl
  have ha : audits (⟨162, by decide⟩ : Fin 206) = tR162 := rfl
  rw [hp, ha]
  exact hR162

private theorem checkedR163 : auditOK (⟨163, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨163, by decide⟩ : Fin 206) = pR163 := rfl
  have ha : audits (⟨163, by decide⟩ : Fin 206) = tR163 := rfl
  rw [hp, ha]
  exact hR163

private theorem checkedR164 : auditOK (⟨164, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨164, by decide⟩ : Fin 206) = pR164 := rfl
  have ha : audits (⟨164, by decide⟩ : Fin 206) = tR164 := rfl
  rw [hp, ha]
  exact hR164

private theorem checkedR165 : auditOK (⟨165, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨165, by decide⟩ : Fin 206) = pR165 := rfl
  have ha : audits (⟨165, by decide⟩ : Fin 206) = tR165 := rfl
  rw [hp, ha]
  exact hR165

private theorem checkedR166 : auditOK (⟨166, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨166, by decide⟩ : Fin 206) = pR166 := rfl
  have ha : audits (⟨166, by decide⟩ : Fin 206) = tR166 := rfl
  rw [hp, ha]
  exact hR166

private theorem checkedR167 : auditOK (⟨167, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨167, by decide⟩ : Fin 206) = pR167 := rfl
  have ha : audits (⟨167, by decide⟩ : Fin 206) = tR167 := rfl
  rw [hp, ha]
  exact hR167

private theorem checkedR168 : auditOK (⟨168, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨168, by decide⟩ : Fin 206) = pR168 := rfl
  have ha : audits (⟨168, by decide⟩ : Fin 206) = tR168 := rfl
  rw [hp, ha]
  exact hR168

private theorem checkedR169 : auditOK (⟨169, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨169, by decide⟩ : Fin 206) = pR169 := rfl
  have ha : audits (⟨169, by decide⟩ : Fin 206) = tR169 := rfl
  rw [hp, ha]
  exact hR169

private theorem checkedR170 : auditOK (⟨170, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨170, by decide⟩ : Fin 206) = pR170 := rfl
  have ha : audits (⟨170, by decide⟩ : Fin 206) = tR170 := rfl
  rw [hp, ha]
  exact hR170

private theorem checkedR171 : auditOK (⟨171, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨171, by decide⟩ : Fin 206) = pR171 := rfl
  have ha : audits (⟨171, by decide⟩ : Fin 206) = tR171 := rfl
  rw [hp, ha]
  exact hR171

private theorem checkedR172 : auditOK (⟨172, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨172, by decide⟩ : Fin 206) = pR172 := rfl
  have ha : audits (⟨172, by decide⟩ : Fin 206) = tR172 := rfl
  rw [hp, ha]
  exact hR172

private theorem checkedR173 : auditOK (⟨173, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨173, by decide⟩ : Fin 206) = pR173 := rfl
  have ha : audits (⟨173, by decide⟩ : Fin 206) = tR173 := rfl
  rw [hp, ha]
  exact hR173

private theorem checkedR174 : auditOK (⟨174, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨174, by decide⟩ : Fin 206) = pR174 := rfl
  have ha : audits (⟨174, by decide⟩ : Fin 206) = tR174 := rfl
  rw [hp, ha]
  exact hR174

private theorem checkedR175 : auditOK (⟨175, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨175, by decide⟩ : Fin 206) = pR175 := rfl
  have ha : audits (⟨175, by decide⟩ : Fin 206) = tR175 := rfl
  rw [hp, ha]
  exact hR175

private theorem checkedR176 : auditOK (⟨176, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨176, by decide⟩ : Fin 206) = pR176 := rfl
  have ha : audits (⟨176, by decide⟩ : Fin 206) = tR176 := rfl
  rw [hp, ha]
  exact hR176

private theorem checkedR177 : auditOK (⟨177, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨177, by decide⟩ : Fin 206) = pR177 := rfl
  have ha : audits (⟨177, by decide⟩ : Fin 206) = tR177 := rfl
  rw [hp, ha]
  exact hR177

private theorem checkedR178 : auditOK (⟨178, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨178, by decide⟩ : Fin 206) = pR178 := rfl
  have ha : audits (⟨178, by decide⟩ : Fin 206) = tR178 := rfl
  rw [hp, ha]
  exact hR178

private theorem checkedR179 : auditOK (⟨179, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨179, by decide⟩ : Fin 206) = pR179 := rfl
  have ha : audits (⟨179, by decide⟩ : Fin 206) = tR179 := rfl
  rw [hp, ha]
  exact hR179

private theorem checkedR180 : auditOK (⟨180, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨180, by decide⟩ : Fin 206) = pR180 := rfl
  have ha : audits (⟨180, by decide⟩ : Fin 206) = tR180 := rfl
  rw [hp, ha]
  exact hR180

private theorem checkedR181 : auditOK (⟨181, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨181, by decide⟩ : Fin 206) = pR181 := rfl
  have ha : audits (⟨181, by decide⟩ : Fin 206) = tR181 := rfl
  rw [hp, ha]
  exact hR181

private theorem checkedR182 : auditOK (⟨182, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨182, by decide⟩ : Fin 206) = pR182 := rfl
  have ha : audits (⟨182, by decide⟩ : Fin 206) = tR182 := rfl
  rw [hp, ha]
  exact hR182

private theorem checkedR183 : auditOK (⟨183, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨183, by decide⟩ : Fin 206) = pR183 := rfl
  have ha : audits (⟨183, by decide⟩ : Fin 206) = tR183 := rfl
  rw [hp, ha]
  exact hR183

private theorem checkedR184 : auditOK (⟨184, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨184, by decide⟩ : Fin 206) = pR184 := rfl
  have ha : audits (⟨184, by decide⟩ : Fin 206) = tR184 := rfl
  rw [hp, ha]
  exact hR184

private theorem checkedR185 : auditOK (⟨185, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨185, by decide⟩ : Fin 206) = pR185 := rfl
  have ha : audits (⟨185, by decide⟩ : Fin 206) = tR185 := rfl
  rw [hp, ha]
  exact hR185

private theorem checkedR186 : auditOK (⟨186, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨186, by decide⟩ : Fin 206) = pR186 := rfl
  have ha : audits (⟨186, by decide⟩ : Fin 206) = tR186 := rfl
  rw [hp, ha]
  exact hR186

private theorem checkedR187 : auditOK (⟨187, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨187, by decide⟩ : Fin 206) = pR187 := rfl
  have ha : audits (⟨187, by decide⟩ : Fin 206) = tR187 := rfl
  rw [hp, ha]
  exact hR187

private theorem checkedR188 : auditOK (⟨188, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨188, by decide⟩ : Fin 206) = pR188 := rfl
  have ha : audits (⟨188, by decide⟩ : Fin 206) = tR188 := rfl
  rw [hp, ha]
  exact hR188

private theorem checkedR189 : auditOK (⟨189, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨189, by decide⟩ : Fin 206) = pR189 := rfl
  have ha : audits (⟨189, by decide⟩ : Fin 206) = tR189 := rfl
  rw [hp, ha]
  exact hR189

private theorem checkedR190 : auditOK (⟨190, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨190, by decide⟩ : Fin 206) = pR190 := rfl
  have ha : audits (⟨190, by decide⟩ : Fin 206) = tR190 := rfl
  rw [hp, ha]
  exact hR190

private theorem checkedR191 : auditOK (⟨191, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨191, by decide⟩ : Fin 206) = pR191 := rfl
  have ha : audits (⟨191, by decide⟩ : Fin 206) = tR191 := rfl
  rw [hp, ha]
  exact hR191

private theorem checkedR192 : auditOK (⟨192, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨192, by decide⟩ : Fin 206) = pR192 := rfl
  have ha : audits (⟨192, by decide⟩ : Fin 206) = tR192 := rfl
  rw [hp, ha]
  exact hR192

private theorem checkedR193 : auditOK (⟨193, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨193, by decide⟩ : Fin 206) = pR193 := rfl
  have ha : audits (⟨193, by decide⟩ : Fin 206) = tR193 := rfl
  rw [hp, ha]
  exact hR193

private theorem checkedR194 : auditOK (⟨194, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨194, by decide⟩ : Fin 206) = pR194 := rfl
  have ha : audits (⟨194, by decide⟩ : Fin 206) = tR194 := rfl
  rw [hp, ha]
  exact hR194

private theorem checkedR195 : auditOK (⟨195, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨195, by decide⟩ : Fin 206) = pR195 := rfl
  have ha : audits (⟨195, by decide⟩ : Fin 206) = tR195 := rfl
  rw [hp, ha]
  exact hR195

private theorem checkedR196 : auditOK (⟨196, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨196, by decide⟩ : Fin 206) = pR196 := rfl
  have ha : audits (⟨196, by decide⟩ : Fin 206) = tR196 := rfl
  rw [hp, ha]
  exact hR196

private theorem checkedR197 : auditOK (⟨197, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨197, by decide⟩ : Fin 206) = pR197 := rfl
  have ha : audits (⟨197, by decide⟩ : Fin 206) = tR197 := rfl
  rw [hp, ha]
  exact hR197

private theorem checkedR198 : auditOK (⟨198, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨198, by decide⟩ : Fin 206) = pR198 := rfl
  have ha : audits (⟨198, by decide⟩ : Fin 206) = tR198 := rfl
  rw [hp, ha]
  exact hR198

private theorem checkedR199 : auditOK (⟨199, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨199, by decide⟩ : Fin 206) = pR199 := rfl
  have ha : audits (⟨199, by decide⟩ : Fin 206) = tR199 := rfl
  rw [hp, ha]
  exact hR199

private theorem checkedR200 : auditOK (⟨200, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨200, by decide⟩ : Fin 206) = pR200 := rfl
  have ha : audits (⟨200, by decide⟩ : Fin 206) = tR200 := rfl
  rw [hp, ha]
  exact hR200

private theorem checkedR201 : auditOK (⟨201, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨201, by decide⟩ : Fin 206) = pR201 := rfl
  have ha : audits (⟨201, by decide⟩ : Fin 206) = tR201 := rfl
  rw [hp, ha]
  exact hR201

private theorem checkedR202 : auditOK (⟨202, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨202, by decide⟩ : Fin 206) = pR202 := rfl
  have ha : audits (⟨202, by decide⟩ : Fin 206) = tR202 := rfl
  rw [hp, ha]
  exact hR202

private theorem checkedR203 : auditOK (⟨203, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨203, by decide⟩ : Fin 206) = pR203 := rfl
  have ha : audits (⟨203, by decide⟩ : Fin 206) = tR203 := rfl
  rw [hp, ha]
  exact hR203

private theorem checkedR204 : auditOK (⟨204, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨204, by decide⟩ : Fin 206) = pR204 := rfl
  have ha : audits (⟨204, by decide⟩ : Fin 206) = tR204 := rfl
  rw [hp, ha]
  exact hR204

private theorem checkedR205 : auditOK (⟨205, by decide⟩ : Fin 206) := by
  unfold auditOK
  rw [packedPrefixCheck_eq]
  have hp : regionTable (⟨205, by decide⟩ : Fin 206) = pR205 := rfl
  have ha : audits (⟨205, by decide⟩ : Fin 206) = tR205 := rfl
  rw [hp, ha]
  exact hR205

private theorem checkedRange0_1 : ∀ i : Fin 206, 0 ≤ i.val → i.val < 1 → auditOK i :=
  intervalSingle auditOK 0 (by decide) checkedR0

private theorem checkedRange1_2 : ∀ i : Fin 206, 1 ≤ i.val → i.val < 2 → auditOK i :=
  intervalSingle auditOK 1 (by decide) checkedR1

private theorem checkedRange2_3 : ∀ i : Fin 206, 2 ≤ i.val → i.val < 3 → auditOK i :=
  intervalSingle auditOK 2 (by decide) checkedR2

private theorem checkedRange1_3 : ∀ i : Fin 206, 1 ≤ i.val → i.val < 3 → auditOK i :=
  intervalSplit auditOK 1 2 3 checkedRange1_2 checkedRange2_3

private theorem checkedRange0_3 : ∀ i : Fin 206, 0 ≤ i.val → i.val < 3 → auditOK i :=
  intervalSplit auditOK 0 1 3 checkedRange0_1 checkedRange1_3

private theorem checkedRange3_4 : ∀ i : Fin 206, 3 ≤ i.val → i.val < 4 → auditOK i :=
  intervalSingle auditOK 3 (by decide) checkedR3

private theorem checkedRange4_5 : ∀ i : Fin 206, 4 ≤ i.val → i.val < 5 → auditOK i :=
  intervalSingle auditOK 4 (by decide) checkedR4

private theorem checkedRange5_6 : ∀ i : Fin 206, 5 ≤ i.val → i.val < 6 → auditOK i :=
  intervalSingle auditOK 5 (by decide) checkedR5

private theorem checkedRange4_6 : ∀ i : Fin 206, 4 ≤ i.val → i.val < 6 → auditOK i :=
  intervalSplit auditOK 4 5 6 checkedRange4_5 checkedRange5_6

private theorem checkedRange3_6 : ∀ i : Fin 206, 3 ≤ i.val → i.val < 6 → auditOK i :=
  intervalSplit auditOK 3 4 6 checkedRange3_4 checkedRange4_6

private theorem checkedRange0_6 : ∀ i : Fin 206, 0 ≤ i.val → i.val < 6 → auditOK i :=
  intervalSplit auditOK 0 3 6 checkedRange0_3 checkedRange3_6

private theorem checkedRange6_7 : ∀ i : Fin 206, 6 ≤ i.val → i.val < 7 → auditOK i :=
  intervalSingle auditOK 6 (by decide) checkedR6

private theorem checkedRange7_8 : ∀ i : Fin 206, 7 ≤ i.val → i.val < 8 → auditOK i :=
  intervalSingle auditOK 7 (by decide) checkedR7

private theorem checkedRange8_9 : ∀ i : Fin 206, 8 ≤ i.val → i.val < 9 → auditOK i :=
  intervalSingle auditOK 8 (by decide) checkedR8

private theorem checkedRange7_9 : ∀ i : Fin 206, 7 ≤ i.val → i.val < 9 → auditOK i :=
  intervalSplit auditOK 7 8 9 checkedRange7_8 checkedRange8_9

private theorem checkedRange6_9 : ∀ i : Fin 206, 6 ≤ i.val → i.val < 9 → auditOK i :=
  intervalSplit auditOK 6 7 9 checkedRange6_7 checkedRange7_9

private theorem checkedRange9_10 : ∀ i : Fin 206, 9 ≤ i.val → i.val < 10 → auditOK i :=
  intervalSingle auditOK 9 (by decide) checkedR9

private theorem checkedRange10_11 : ∀ i : Fin 206, 10 ≤ i.val → i.val < 11 → auditOK i :=
  intervalSingle auditOK 10 (by decide) checkedR10

private theorem checkedRange11_12 : ∀ i : Fin 206, 11 ≤ i.val → i.val < 12 → auditOK i :=
  intervalSingle auditOK 11 (by decide) checkedR11

private theorem checkedRange10_12 : ∀ i : Fin 206, 10 ≤ i.val → i.val < 12 → auditOK i :=
  intervalSplit auditOK 10 11 12 checkedRange10_11 checkedRange11_12

private theorem checkedRange9_12 : ∀ i : Fin 206, 9 ≤ i.val → i.val < 12 → auditOK i :=
  intervalSplit auditOK 9 10 12 checkedRange9_10 checkedRange10_12

private theorem checkedRange6_12 : ∀ i : Fin 206, 6 ≤ i.val → i.val < 12 → auditOK i :=
  intervalSplit auditOK 6 9 12 checkedRange6_9 checkedRange9_12

private theorem checkedRange0_12 : ∀ i : Fin 206, 0 ≤ i.val → i.val < 12 → auditOK i :=
  intervalSplit auditOK 0 6 12 checkedRange0_6 checkedRange6_12

private theorem checkedRange12_13 : ∀ i : Fin 206, 12 ≤ i.val → i.val < 13 → auditOK i :=
  intervalSingle auditOK 12 (by decide) checkedR12

private theorem checkedRange13_14 : ∀ i : Fin 206, 13 ≤ i.val → i.val < 14 → auditOK i :=
  intervalSingle auditOK 13 (by decide) checkedR13

private theorem checkedRange14_15 : ∀ i : Fin 206, 14 ≤ i.val → i.val < 15 → auditOK i :=
  intervalSingle auditOK 14 (by decide) checkedR14

private theorem checkedRange13_15 : ∀ i : Fin 206, 13 ≤ i.val → i.val < 15 → auditOK i :=
  intervalSplit auditOK 13 14 15 checkedRange13_14 checkedRange14_15

private theorem checkedRange12_15 : ∀ i : Fin 206, 12 ≤ i.val → i.val < 15 → auditOK i :=
  intervalSplit auditOK 12 13 15 checkedRange12_13 checkedRange13_15

private theorem checkedRange15_16 : ∀ i : Fin 206, 15 ≤ i.val → i.val < 16 → auditOK i :=
  intervalSingle auditOK 15 (by decide) checkedR15

private theorem checkedRange16_17 : ∀ i : Fin 206, 16 ≤ i.val → i.val < 17 → auditOK i :=
  intervalSingle auditOK 16 (by decide) checkedR16

private theorem checkedRange17_18 : ∀ i : Fin 206, 17 ≤ i.val → i.val < 18 → auditOK i :=
  intervalSingle auditOK 17 (by decide) checkedR17

private theorem checkedRange16_18 : ∀ i : Fin 206, 16 ≤ i.val → i.val < 18 → auditOK i :=
  intervalSplit auditOK 16 17 18 checkedRange16_17 checkedRange17_18

private theorem checkedRange15_18 : ∀ i : Fin 206, 15 ≤ i.val → i.val < 18 → auditOK i :=
  intervalSplit auditOK 15 16 18 checkedRange15_16 checkedRange16_18

private theorem checkedRange12_18 : ∀ i : Fin 206, 12 ≤ i.val → i.val < 18 → auditOK i :=
  intervalSplit auditOK 12 15 18 checkedRange12_15 checkedRange15_18

private theorem checkedRange18_19 : ∀ i : Fin 206, 18 ≤ i.val → i.val < 19 → auditOK i :=
  intervalSingle auditOK 18 (by decide) checkedR18

private theorem checkedRange19_20 : ∀ i : Fin 206, 19 ≤ i.val → i.val < 20 → auditOK i :=
  intervalSingle auditOK 19 (by decide) checkedR19

private theorem checkedRange20_21 : ∀ i : Fin 206, 20 ≤ i.val → i.val < 21 → auditOK i :=
  intervalSingle auditOK 20 (by decide) checkedR20

private theorem checkedRange19_21 : ∀ i : Fin 206, 19 ≤ i.val → i.val < 21 → auditOK i :=
  intervalSplit auditOK 19 20 21 checkedRange19_20 checkedRange20_21

private theorem checkedRange18_21 : ∀ i : Fin 206, 18 ≤ i.val → i.val < 21 → auditOK i :=
  intervalSplit auditOK 18 19 21 checkedRange18_19 checkedRange19_21

private theorem checkedRange21_22 : ∀ i : Fin 206, 21 ≤ i.val → i.val < 22 → auditOK i :=
  intervalSingle auditOK 21 (by decide) checkedR21

private theorem checkedRange22_23 : ∀ i : Fin 206, 22 ≤ i.val → i.val < 23 → auditOK i :=
  intervalSingle auditOK 22 (by decide) checkedR22

private theorem checkedRange21_23 : ∀ i : Fin 206, 21 ≤ i.val → i.val < 23 → auditOK i :=
  intervalSplit auditOK 21 22 23 checkedRange21_22 checkedRange22_23

private theorem checkedRange23_24 : ∀ i : Fin 206, 23 ≤ i.val → i.val < 24 → auditOK i :=
  intervalSingle auditOK 23 (by decide) checkedR23

private theorem checkedRange24_25 : ∀ i : Fin 206, 24 ≤ i.val → i.val < 25 → auditOK i :=
  intervalSingle auditOK 24 (by decide) checkedR24

private theorem checkedRange23_25 : ∀ i : Fin 206, 23 ≤ i.val → i.val < 25 → auditOK i :=
  intervalSplit auditOK 23 24 25 checkedRange23_24 checkedRange24_25

private theorem checkedRange21_25 : ∀ i : Fin 206, 21 ≤ i.val → i.val < 25 → auditOK i :=
  intervalSplit auditOK 21 23 25 checkedRange21_23 checkedRange23_25

private theorem checkedRange18_25 : ∀ i : Fin 206, 18 ≤ i.val → i.val < 25 → auditOK i :=
  intervalSplit auditOK 18 21 25 checkedRange18_21 checkedRange21_25

private theorem checkedRange12_25 : ∀ i : Fin 206, 12 ≤ i.val → i.val < 25 → auditOK i :=
  intervalSplit auditOK 12 18 25 checkedRange12_18 checkedRange18_25

private theorem checkedRange0_25 : ∀ i : Fin 206, 0 ≤ i.val → i.val < 25 → auditOK i :=
  intervalSplit auditOK 0 12 25 checkedRange0_12 checkedRange12_25

private theorem checkedRange25_26 : ∀ i : Fin 206, 25 ≤ i.val → i.val < 26 → auditOK i :=
  intervalSingle auditOK 25 (by decide) checkedR25

private theorem checkedRange26_27 : ∀ i : Fin 206, 26 ≤ i.val → i.val < 27 → auditOK i :=
  intervalSingle auditOK 26 (by decide) checkedR26

private theorem checkedRange27_28 : ∀ i : Fin 206, 27 ≤ i.val → i.val < 28 → auditOK i :=
  intervalSingle auditOK 27 (by decide) checkedR27

private theorem checkedRange26_28 : ∀ i : Fin 206, 26 ≤ i.val → i.val < 28 → auditOK i :=
  intervalSplit auditOK 26 27 28 checkedRange26_27 checkedRange27_28

private theorem checkedRange25_28 : ∀ i : Fin 206, 25 ≤ i.val → i.val < 28 → auditOK i :=
  intervalSplit auditOK 25 26 28 checkedRange25_26 checkedRange26_28

private theorem checkedRange28_29 : ∀ i : Fin 206, 28 ≤ i.val → i.val < 29 → auditOK i :=
  intervalSingle auditOK 28 (by decide) checkedR28

private theorem checkedRange29_30 : ∀ i : Fin 206, 29 ≤ i.val → i.val < 30 → auditOK i :=
  intervalSingle auditOK 29 (by decide) checkedR29

private theorem checkedRange30_31 : ∀ i : Fin 206, 30 ≤ i.val → i.val < 31 → auditOK i :=
  intervalSingle auditOK 30 (by decide) checkedR30

private theorem checkedRange29_31 : ∀ i : Fin 206, 29 ≤ i.val → i.val < 31 → auditOK i :=
  intervalSplit auditOK 29 30 31 checkedRange29_30 checkedRange30_31

private theorem checkedRange28_31 : ∀ i : Fin 206, 28 ≤ i.val → i.val < 31 → auditOK i :=
  intervalSplit auditOK 28 29 31 checkedRange28_29 checkedRange29_31

private theorem checkedRange25_31 : ∀ i : Fin 206, 25 ≤ i.val → i.val < 31 → auditOK i :=
  intervalSplit auditOK 25 28 31 checkedRange25_28 checkedRange28_31

private theorem checkedRange31_32 : ∀ i : Fin 206, 31 ≤ i.val → i.val < 32 → auditOK i :=
  intervalSingle auditOK 31 (by decide) checkedR31

private theorem checkedRange32_33 : ∀ i : Fin 206, 32 ≤ i.val → i.val < 33 → auditOK i :=
  intervalSingle auditOK 32 (by decide) checkedR32

private theorem checkedRange33_34 : ∀ i : Fin 206, 33 ≤ i.val → i.val < 34 → auditOK i :=
  intervalSingle auditOK 33 (by decide) checkedR33

private theorem checkedRange32_34 : ∀ i : Fin 206, 32 ≤ i.val → i.val < 34 → auditOK i :=
  intervalSplit auditOK 32 33 34 checkedRange32_33 checkedRange33_34

private theorem checkedRange31_34 : ∀ i : Fin 206, 31 ≤ i.val → i.val < 34 → auditOK i :=
  intervalSplit auditOK 31 32 34 checkedRange31_32 checkedRange32_34

private theorem checkedRange34_35 : ∀ i : Fin 206, 34 ≤ i.val → i.val < 35 → auditOK i :=
  intervalSingle auditOK 34 (by decide) checkedR34

private theorem checkedRange35_36 : ∀ i : Fin 206, 35 ≤ i.val → i.val < 36 → auditOK i :=
  intervalSingle auditOK 35 (by decide) checkedR35

private theorem checkedRange34_36 : ∀ i : Fin 206, 34 ≤ i.val → i.val < 36 → auditOK i :=
  intervalSplit auditOK 34 35 36 checkedRange34_35 checkedRange35_36

private theorem checkedRange36_37 : ∀ i : Fin 206, 36 ≤ i.val → i.val < 37 → auditOK i :=
  intervalSingle auditOK 36 (by decide) checkedR36

private theorem checkedRange37_38 : ∀ i : Fin 206, 37 ≤ i.val → i.val < 38 → auditOK i :=
  intervalSingle auditOK 37 (by decide) checkedR37

private theorem checkedRange36_38 : ∀ i : Fin 206, 36 ≤ i.val → i.val < 38 → auditOK i :=
  intervalSplit auditOK 36 37 38 checkedRange36_37 checkedRange37_38

private theorem checkedRange34_38 : ∀ i : Fin 206, 34 ≤ i.val → i.val < 38 → auditOK i :=
  intervalSplit auditOK 34 36 38 checkedRange34_36 checkedRange36_38

private theorem checkedRange31_38 : ∀ i : Fin 206, 31 ≤ i.val → i.val < 38 → auditOK i :=
  intervalSplit auditOK 31 34 38 checkedRange31_34 checkedRange34_38

private theorem checkedRange25_38 : ∀ i : Fin 206, 25 ≤ i.val → i.val < 38 → auditOK i :=
  intervalSplit auditOK 25 31 38 checkedRange25_31 checkedRange31_38

private theorem checkedRange38_39 : ∀ i : Fin 206, 38 ≤ i.val → i.val < 39 → auditOK i :=
  intervalSingle auditOK 38 (by decide) checkedR38

private theorem checkedRange39_40 : ∀ i : Fin 206, 39 ≤ i.val → i.val < 40 → auditOK i :=
  intervalSingle auditOK 39 (by decide) checkedR39

private theorem checkedRange40_41 : ∀ i : Fin 206, 40 ≤ i.val → i.val < 41 → auditOK i :=
  intervalSingle auditOK 40 (by decide) checkedR40

private theorem checkedRange39_41 : ∀ i : Fin 206, 39 ≤ i.val → i.val < 41 → auditOK i :=
  intervalSplit auditOK 39 40 41 checkedRange39_40 checkedRange40_41

private theorem checkedRange38_41 : ∀ i : Fin 206, 38 ≤ i.val → i.val < 41 → auditOK i :=
  intervalSplit auditOK 38 39 41 checkedRange38_39 checkedRange39_41

private theorem checkedRange41_42 : ∀ i : Fin 206, 41 ≤ i.val → i.val < 42 → auditOK i :=
  intervalSingle auditOK 41 (by decide) checkedR41

private theorem checkedRange42_43 : ∀ i : Fin 206, 42 ≤ i.val → i.val < 43 → auditOK i :=
  intervalSingle auditOK 42 (by decide) checkedR42

private theorem checkedRange43_44 : ∀ i : Fin 206, 43 ≤ i.val → i.val < 44 → auditOK i :=
  intervalSingle auditOK 43 (by decide) checkedR43

private theorem checkedRange42_44 : ∀ i : Fin 206, 42 ≤ i.val → i.val < 44 → auditOK i :=
  intervalSplit auditOK 42 43 44 checkedRange42_43 checkedRange43_44

private theorem checkedRange41_44 : ∀ i : Fin 206, 41 ≤ i.val → i.val < 44 → auditOK i :=
  intervalSplit auditOK 41 42 44 checkedRange41_42 checkedRange42_44

private theorem checkedRange38_44 : ∀ i : Fin 206, 38 ≤ i.val → i.val < 44 → auditOK i :=
  intervalSplit auditOK 38 41 44 checkedRange38_41 checkedRange41_44

private theorem checkedRange44_45 : ∀ i : Fin 206, 44 ≤ i.val → i.val < 45 → auditOK i :=
  intervalSingle auditOK 44 (by decide) checkedR44

private theorem checkedRange45_46 : ∀ i : Fin 206, 45 ≤ i.val → i.val < 46 → auditOK i :=
  intervalSingle auditOK 45 (by decide) checkedR45

private theorem checkedRange46_47 : ∀ i : Fin 206, 46 ≤ i.val → i.val < 47 → auditOK i :=
  intervalSingle auditOK 46 (by decide) checkedR46

private theorem checkedRange45_47 : ∀ i : Fin 206, 45 ≤ i.val → i.val < 47 → auditOK i :=
  intervalSplit auditOK 45 46 47 checkedRange45_46 checkedRange46_47

private theorem checkedRange44_47 : ∀ i : Fin 206, 44 ≤ i.val → i.val < 47 → auditOK i :=
  intervalSplit auditOK 44 45 47 checkedRange44_45 checkedRange45_47

private theorem checkedRange47_48 : ∀ i : Fin 206, 47 ≤ i.val → i.val < 48 → auditOK i :=
  intervalSingle auditOK 47 (by decide) checkedR47

private theorem checkedRange48_49 : ∀ i : Fin 206, 48 ≤ i.val → i.val < 49 → auditOK i :=
  intervalSingle auditOK 48 (by decide) checkedR48

private theorem checkedRange47_49 : ∀ i : Fin 206, 47 ≤ i.val → i.val < 49 → auditOK i :=
  intervalSplit auditOK 47 48 49 checkedRange47_48 checkedRange48_49

private theorem checkedRange49_50 : ∀ i : Fin 206, 49 ≤ i.val → i.val < 50 → auditOK i :=
  intervalSingle auditOK 49 (by decide) checkedR49

private theorem checkedRange50_51 : ∀ i : Fin 206, 50 ≤ i.val → i.val < 51 → auditOK i :=
  intervalSingle auditOK 50 (by decide) checkedR50

private theorem checkedRange49_51 : ∀ i : Fin 206, 49 ≤ i.val → i.val < 51 → auditOK i :=
  intervalSplit auditOK 49 50 51 checkedRange49_50 checkedRange50_51

private theorem checkedRange47_51 : ∀ i : Fin 206, 47 ≤ i.val → i.val < 51 → auditOK i :=
  intervalSplit auditOK 47 49 51 checkedRange47_49 checkedRange49_51

private theorem checkedRange44_51 : ∀ i : Fin 206, 44 ≤ i.val → i.val < 51 → auditOK i :=
  intervalSplit auditOK 44 47 51 checkedRange44_47 checkedRange47_51

private theorem checkedRange38_51 : ∀ i : Fin 206, 38 ≤ i.val → i.val < 51 → auditOK i :=
  intervalSplit auditOK 38 44 51 checkedRange38_44 checkedRange44_51

private theorem checkedRange25_51 : ∀ i : Fin 206, 25 ≤ i.val → i.val < 51 → auditOK i :=
  intervalSplit auditOK 25 38 51 checkedRange25_38 checkedRange38_51

private theorem checkedRange0_51 : ∀ i : Fin 206, 0 ≤ i.val → i.val < 51 → auditOK i :=
  intervalSplit auditOK 0 25 51 checkedRange0_25 checkedRange25_51

private theorem checkedRange51_52 : ∀ i : Fin 206, 51 ≤ i.val → i.val < 52 → auditOK i :=
  intervalSingle auditOK 51 (by decide) checkedR51

private theorem checkedRange52_53 : ∀ i : Fin 206, 52 ≤ i.val → i.val < 53 → auditOK i :=
  intervalSingle auditOK 52 (by decide) checkedR52

private theorem checkedRange53_54 : ∀ i : Fin 206, 53 ≤ i.val → i.val < 54 → auditOK i :=
  intervalSingle auditOK 53 (by decide) checkedR53

private theorem checkedRange52_54 : ∀ i : Fin 206, 52 ≤ i.val → i.val < 54 → auditOK i :=
  intervalSplit auditOK 52 53 54 checkedRange52_53 checkedRange53_54

private theorem checkedRange51_54 : ∀ i : Fin 206, 51 ≤ i.val → i.val < 54 → auditOK i :=
  intervalSplit auditOK 51 52 54 checkedRange51_52 checkedRange52_54

private theorem checkedRange54_55 : ∀ i : Fin 206, 54 ≤ i.val → i.val < 55 → auditOK i :=
  intervalSingle auditOK 54 (by decide) checkedR54

private theorem checkedRange55_56 : ∀ i : Fin 206, 55 ≤ i.val → i.val < 56 → auditOK i :=
  intervalSingle auditOK 55 (by decide) checkedR55

private theorem checkedRange56_57 : ∀ i : Fin 206, 56 ≤ i.val → i.val < 57 → auditOK i :=
  intervalSingle auditOK 56 (by decide) checkedR56

private theorem checkedRange55_57 : ∀ i : Fin 206, 55 ≤ i.val → i.val < 57 → auditOK i :=
  intervalSplit auditOK 55 56 57 checkedRange55_56 checkedRange56_57

private theorem checkedRange54_57 : ∀ i : Fin 206, 54 ≤ i.val → i.val < 57 → auditOK i :=
  intervalSplit auditOK 54 55 57 checkedRange54_55 checkedRange55_57

private theorem checkedRange51_57 : ∀ i : Fin 206, 51 ≤ i.val → i.val < 57 → auditOK i :=
  intervalSplit auditOK 51 54 57 checkedRange51_54 checkedRange54_57

private theorem checkedRange57_58 : ∀ i : Fin 206, 57 ≤ i.val → i.val < 58 → auditOK i :=
  intervalSingle auditOK 57 (by decide) checkedR57

private theorem checkedRange58_59 : ∀ i : Fin 206, 58 ≤ i.val → i.val < 59 → auditOK i :=
  intervalSingle auditOK 58 (by decide) checkedR58

private theorem checkedRange59_60 : ∀ i : Fin 206, 59 ≤ i.val → i.val < 60 → auditOK i :=
  intervalSingle auditOK 59 (by decide) checkedR59

private theorem checkedRange58_60 : ∀ i : Fin 206, 58 ≤ i.val → i.val < 60 → auditOK i :=
  intervalSplit auditOK 58 59 60 checkedRange58_59 checkedRange59_60

private theorem checkedRange57_60 : ∀ i : Fin 206, 57 ≤ i.val → i.val < 60 → auditOK i :=
  intervalSplit auditOK 57 58 60 checkedRange57_58 checkedRange58_60

private theorem checkedRange60_61 : ∀ i : Fin 206, 60 ≤ i.val → i.val < 61 → auditOK i :=
  intervalSingle auditOK 60 (by decide) checkedR60

private theorem checkedRange61_62 : ∀ i : Fin 206, 61 ≤ i.val → i.val < 62 → auditOK i :=
  intervalSingle auditOK 61 (by decide) checkedR61

private theorem checkedRange60_62 : ∀ i : Fin 206, 60 ≤ i.val → i.val < 62 → auditOK i :=
  intervalSplit auditOK 60 61 62 checkedRange60_61 checkedRange61_62

private theorem checkedRange62_63 : ∀ i : Fin 206, 62 ≤ i.val → i.val < 63 → auditOK i :=
  intervalSingle auditOK 62 (by decide) checkedR62

private theorem checkedRange63_64 : ∀ i : Fin 206, 63 ≤ i.val → i.val < 64 → auditOK i :=
  intervalSingle auditOK 63 (by decide) checkedR63

private theorem checkedRange62_64 : ∀ i : Fin 206, 62 ≤ i.val → i.val < 64 → auditOK i :=
  intervalSplit auditOK 62 63 64 checkedRange62_63 checkedRange63_64

private theorem checkedRange60_64 : ∀ i : Fin 206, 60 ≤ i.val → i.val < 64 → auditOK i :=
  intervalSplit auditOK 60 62 64 checkedRange60_62 checkedRange62_64

private theorem checkedRange57_64 : ∀ i : Fin 206, 57 ≤ i.val → i.val < 64 → auditOK i :=
  intervalSplit auditOK 57 60 64 checkedRange57_60 checkedRange60_64

private theorem checkedRange51_64 : ∀ i : Fin 206, 51 ≤ i.val → i.val < 64 → auditOK i :=
  intervalSplit auditOK 51 57 64 checkedRange51_57 checkedRange57_64

private theorem checkedRange64_65 : ∀ i : Fin 206, 64 ≤ i.val → i.val < 65 → auditOK i :=
  intervalSingle auditOK 64 (by decide) checkedR64

private theorem checkedRange65_66 : ∀ i : Fin 206, 65 ≤ i.val → i.val < 66 → auditOK i :=
  intervalSingle auditOK 65 (by decide) checkedR65

private theorem checkedRange66_67 : ∀ i : Fin 206, 66 ≤ i.val → i.val < 67 → auditOK i :=
  intervalSingle auditOK 66 (by decide) checkedR66

private theorem checkedRange65_67 : ∀ i : Fin 206, 65 ≤ i.val → i.val < 67 → auditOK i :=
  intervalSplit auditOK 65 66 67 checkedRange65_66 checkedRange66_67

private theorem checkedRange64_67 : ∀ i : Fin 206, 64 ≤ i.val → i.val < 67 → auditOK i :=
  intervalSplit auditOK 64 65 67 checkedRange64_65 checkedRange65_67

private theorem checkedRange67_68 : ∀ i : Fin 206, 67 ≤ i.val → i.val < 68 → auditOK i :=
  intervalSingle auditOK 67 (by decide) checkedR67

private theorem checkedRange68_69 : ∀ i : Fin 206, 68 ≤ i.val → i.val < 69 → auditOK i :=
  intervalSingle auditOK 68 (by decide) checkedR68

private theorem checkedRange69_70 : ∀ i : Fin 206, 69 ≤ i.val → i.val < 70 → auditOK i :=
  intervalSingle auditOK 69 (by decide) checkedR69

private theorem checkedRange68_70 : ∀ i : Fin 206, 68 ≤ i.val → i.val < 70 → auditOK i :=
  intervalSplit auditOK 68 69 70 checkedRange68_69 checkedRange69_70

private theorem checkedRange67_70 : ∀ i : Fin 206, 67 ≤ i.val → i.val < 70 → auditOK i :=
  intervalSplit auditOK 67 68 70 checkedRange67_68 checkedRange68_70

private theorem checkedRange64_70 : ∀ i : Fin 206, 64 ≤ i.val → i.val < 70 → auditOK i :=
  intervalSplit auditOK 64 67 70 checkedRange64_67 checkedRange67_70

private theorem checkedRange70_71 : ∀ i : Fin 206, 70 ≤ i.val → i.val < 71 → auditOK i :=
  intervalSingle auditOK 70 (by decide) checkedR70

private theorem checkedRange71_72 : ∀ i : Fin 206, 71 ≤ i.val → i.val < 72 → auditOK i :=
  intervalSingle auditOK 71 (by decide) checkedR71

private theorem checkedRange72_73 : ∀ i : Fin 206, 72 ≤ i.val → i.val < 73 → auditOK i :=
  intervalSingle auditOK 72 (by decide) checkedR72

private theorem checkedRange71_73 : ∀ i : Fin 206, 71 ≤ i.val → i.val < 73 → auditOK i :=
  intervalSplit auditOK 71 72 73 checkedRange71_72 checkedRange72_73

private theorem checkedRange70_73 : ∀ i : Fin 206, 70 ≤ i.val → i.val < 73 → auditOK i :=
  intervalSplit auditOK 70 71 73 checkedRange70_71 checkedRange71_73

private theorem checkedRange73_74 : ∀ i : Fin 206, 73 ≤ i.val → i.val < 74 → auditOK i :=
  intervalSingle auditOK 73 (by decide) checkedR73

private theorem checkedRange74_75 : ∀ i : Fin 206, 74 ≤ i.val → i.val < 75 → auditOK i :=
  intervalSingle auditOK 74 (by decide) checkedR74

private theorem checkedRange73_75 : ∀ i : Fin 206, 73 ≤ i.val → i.val < 75 → auditOK i :=
  intervalSplit auditOK 73 74 75 checkedRange73_74 checkedRange74_75

private theorem checkedRange75_76 : ∀ i : Fin 206, 75 ≤ i.val → i.val < 76 → auditOK i :=
  intervalSingle auditOK 75 (by decide) checkedR75

private theorem checkedRange76_77 : ∀ i : Fin 206, 76 ≤ i.val → i.val < 77 → auditOK i :=
  intervalSingle auditOK 76 (by decide) checkedR76

private theorem checkedRange75_77 : ∀ i : Fin 206, 75 ≤ i.val → i.val < 77 → auditOK i :=
  intervalSplit auditOK 75 76 77 checkedRange75_76 checkedRange76_77

private theorem checkedRange73_77 : ∀ i : Fin 206, 73 ≤ i.val → i.val < 77 → auditOK i :=
  intervalSplit auditOK 73 75 77 checkedRange73_75 checkedRange75_77

private theorem checkedRange70_77 : ∀ i : Fin 206, 70 ≤ i.val → i.val < 77 → auditOK i :=
  intervalSplit auditOK 70 73 77 checkedRange70_73 checkedRange73_77

private theorem checkedRange64_77 : ∀ i : Fin 206, 64 ≤ i.val → i.val < 77 → auditOK i :=
  intervalSplit auditOK 64 70 77 checkedRange64_70 checkedRange70_77

private theorem checkedRange51_77 : ∀ i : Fin 206, 51 ≤ i.val → i.val < 77 → auditOK i :=
  intervalSplit auditOK 51 64 77 checkedRange51_64 checkedRange64_77

private theorem checkedRange77_78 : ∀ i : Fin 206, 77 ≤ i.val → i.val < 78 → auditOK i :=
  intervalSingle auditOK 77 (by decide) checkedR77

private theorem checkedRange78_79 : ∀ i : Fin 206, 78 ≤ i.val → i.val < 79 → auditOK i :=
  intervalSingle auditOK 78 (by decide) checkedR78

private theorem checkedRange79_80 : ∀ i : Fin 206, 79 ≤ i.val → i.val < 80 → auditOK i :=
  intervalSingle auditOK 79 (by decide) checkedR79

private theorem checkedRange78_80 : ∀ i : Fin 206, 78 ≤ i.val → i.val < 80 → auditOK i :=
  intervalSplit auditOK 78 79 80 checkedRange78_79 checkedRange79_80

private theorem checkedRange77_80 : ∀ i : Fin 206, 77 ≤ i.val → i.val < 80 → auditOK i :=
  intervalSplit auditOK 77 78 80 checkedRange77_78 checkedRange78_80

private theorem checkedRange80_81 : ∀ i : Fin 206, 80 ≤ i.val → i.val < 81 → auditOK i :=
  intervalSingle auditOK 80 (by decide) checkedR80

private theorem checkedRange81_82 : ∀ i : Fin 206, 81 ≤ i.val → i.val < 82 → auditOK i :=
  intervalSingle auditOK 81 (by decide) checkedR81

private theorem checkedRange82_83 : ∀ i : Fin 206, 82 ≤ i.val → i.val < 83 → auditOK i :=
  intervalSingle auditOK 82 (by decide) checkedR82

private theorem checkedRange81_83 : ∀ i : Fin 206, 81 ≤ i.val → i.val < 83 → auditOK i :=
  intervalSplit auditOK 81 82 83 checkedRange81_82 checkedRange82_83

private theorem checkedRange80_83 : ∀ i : Fin 206, 80 ≤ i.val → i.val < 83 → auditOK i :=
  intervalSplit auditOK 80 81 83 checkedRange80_81 checkedRange81_83

private theorem checkedRange77_83 : ∀ i : Fin 206, 77 ≤ i.val → i.val < 83 → auditOK i :=
  intervalSplit auditOK 77 80 83 checkedRange77_80 checkedRange80_83

private theorem checkedRange83_84 : ∀ i : Fin 206, 83 ≤ i.val → i.val < 84 → auditOK i :=
  intervalSingle auditOK 83 (by decide) checkedR83

private theorem checkedRange84_85 : ∀ i : Fin 206, 84 ≤ i.val → i.val < 85 → auditOK i :=
  intervalSingle auditOK 84 (by decide) checkedR84

private theorem checkedRange85_86 : ∀ i : Fin 206, 85 ≤ i.val → i.val < 86 → auditOK i :=
  intervalSingle auditOK 85 (by decide) checkedR85

private theorem checkedRange84_86 : ∀ i : Fin 206, 84 ≤ i.val → i.val < 86 → auditOK i :=
  intervalSplit auditOK 84 85 86 checkedRange84_85 checkedRange85_86

private theorem checkedRange83_86 : ∀ i : Fin 206, 83 ≤ i.val → i.val < 86 → auditOK i :=
  intervalSplit auditOK 83 84 86 checkedRange83_84 checkedRange84_86

private theorem checkedRange86_87 : ∀ i : Fin 206, 86 ≤ i.val → i.val < 87 → auditOK i :=
  intervalSingle auditOK 86 (by decide) checkedR86

private theorem checkedRange87_88 : ∀ i : Fin 206, 87 ≤ i.val → i.val < 88 → auditOK i :=
  intervalSingle auditOK 87 (by decide) checkedR87

private theorem checkedRange86_88 : ∀ i : Fin 206, 86 ≤ i.val → i.val < 88 → auditOK i :=
  intervalSplit auditOK 86 87 88 checkedRange86_87 checkedRange87_88

private theorem checkedRange88_89 : ∀ i : Fin 206, 88 ≤ i.val → i.val < 89 → auditOK i :=
  intervalSingle auditOK 88 (by decide) checkedR88

private theorem checkedRange89_90 : ∀ i : Fin 206, 89 ≤ i.val → i.val < 90 → auditOK i :=
  intervalSingle auditOK 89 (by decide) checkedR89

private theorem checkedRange88_90 : ∀ i : Fin 206, 88 ≤ i.val → i.val < 90 → auditOK i :=
  intervalSplit auditOK 88 89 90 checkedRange88_89 checkedRange89_90

private theorem checkedRange86_90 : ∀ i : Fin 206, 86 ≤ i.val → i.val < 90 → auditOK i :=
  intervalSplit auditOK 86 88 90 checkedRange86_88 checkedRange88_90

private theorem checkedRange83_90 : ∀ i : Fin 206, 83 ≤ i.val → i.val < 90 → auditOK i :=
  intervalSplit auditOK 83 86 90 checkedRange83_86 checkedRange86_90

private theorem checkedRange77_90 : ∀ i : Fin 206, 77 ≤ i.val → i.val < 90 → auditOK i :=
  intervalSplit auditOK 77 83 90 checkedRange77_83 checkedRange83_90

private theorem checkedRange90_91 : ∀ i : Fin 206, 90 ≤ i.val → i.val < 91 → auditOK i :=
  intervalSingle auditOK 90 (by decide) checkedR90

private theorem checkedRange91_92 : ∀ i : Fin 206, 91 ≤ i.val → i.val < 92 → auditOK i :=
  intervalSingle auditOK 91 (by decide) checkedR91

private theorem checkedRange92_93 : ∀ i : Fin 206, 92 ≤ i.val → i.val < 93 → auditOK i :=
  intervalSingle auditOK 92 (by decide) checkedR92

private theorem checkedRange91_93 : ∀ i : Fin 206, 91 ≤ i.val → i.val < 93 → auditOK i :=
  intervalSplit auditOK 91 92 93 checkedRange91_92 checkedRange92_93

private theorem checkedRange90_93 : ∀ i : Fin 206, 90 ≤ i.val → i.val < 93 → auditOK i :=
  intervalSplit auditOK 90 91 93 checkedRange90_91 checkedRange91_93

private theorem checkedRange93_94 : ∀ i : Fin 206, 93 ≤ i.val → i.val < 94 → auditOK i :=
  intervalSingle auditOK 93 (by decide) checkedR93

private theorem checkedRange94_95 : ∀ i : Fin 206, 94 ≤ i.val → i.val < 95 → auditOK i :=
  intervalSingle auditOK 94 (by decide) checkedR94

private theorem checkedRange95_96 : ∀ i : Fin 206, 95 ≤ i.val → i.val < 96 → auditOK i :=
  intervalSingle auditOK 95 (by decide) checkedR95

private theorem checkedRange94_96 : ∀ i : Fin 206, 94 ≤ i.val → i.val < 96 → auditOK i :=
  intervalSplit auditOK 94 95 96 checkedRange94_95 checkedRange95_96

private theorem checkedRange93_96 : ∀ i : Fin 206, 93 ≤ i.val → i.val < 96 → auditOK i :=
  intervalSplit auditOK 93 94 96 checkedRange93_94 checkedRange94_96

private theorem checkedRange90_96 : ∀ i : Fin 206, 90 ≤ i.val → i.val < 96 → auditOK i :=
  intervalSplit auditOK 90 93 96 checkedRange90_93 checkedRange93_96

private theorem checkedRange96_97 : ∀ i : Fin 206, 96 ≤ i.val → i.val < 97 → auditOK i :=
  intervalSingle auditOK 96 (by decide) checkedR96

private theorem checkedRange97_98 : ∀ i : Fin 206, 97 ≤ i.val → i.val < 98 → auditOK i :=
  intervalSingle auditOK 97 (by decide) checkedR97

private theorem checkedRange98_99 : ∀ i : Fin 206, 98 ≤ i.val → i.val < 99 → auditOK i :=
  intervalSingle auditOK 98 (by decide) checkedR98

private theorem checkedRange97_99 : ∀ i : Fin 206, 97 ≤ i.val → i.val < 99 → auditOK i :=
  intervalSplit auditOK 97 98 99 checkedRange97_98 checkedRange98_99

private theorem checkedRange96_99 : ∀ i : Fin 206, 96 ≤ i.val → i.val < 99 → auditOK i :=
  intervalSplit auditOK 96 97 99 checkedRange96_97 checkedRange97_99

private theorem checkedRange99_100 : ∀ i : Fin 206, 99 ≤ i.val → i.val < 100 → auditOK i :=
  intervalSingle auditOK 99 (by decide) checkedR99

private theorem checkedRange100_101 : ∀ i : Fin 206, 100 ≤ i.val → i.val < 101 → auditOK i :=
  intervalSingle auditOK 100 (by decide) checkedR100

private theorem checkedRange99_101 : ∀ i : Fin 206, 99 ≤ i.val → i.val < 101 → auditOK i :=
  intervalSplit auditOK 99 100 101 checkedRange99_100 checkedRange100_101

private theorem checkedRange101_102 : ∀ i : Fin 206, 101 ≤ i.val → i.val < 102 → auditOK i :=
  intervalSingle auditOK 101 (by decide) checkedR101

private theorem checkedRange102_103 : ∀ i : Fin 206, 102 ≤ i.val → i.val < 103 → auditOK i :=
  intervalSingle auditOK 102 (by decide) checkedR102

private theorem checkedRange101_103 : ∀ i : Fin 206, 101 ≤ i.val → i.val < 103 → auditOK i :=
  intervalSplit auditOK 101 102 103 checkedRange101_102 checkedRange102_103

private theorem checkedRange99_103 : ∀ i : Fin 206, 99 ≤ i.val → i.val < 103 → auditOK i :=
  intervalSplit auditOK 99 101 103 checkedRange99_101 checkedRange101_103

private theorem checkedRange96_103 : ∀ i : Fin 206, 96 ≤ i.val → i.val < 103 → auditOK i :=
  intervalSplit auditOK 96 99 103 checkedRange96_99 checkedRange99_103

private theorem checkedRange90_103 : ∀ i : Fin 206, 90 ≤ i.val → i.val < 103 → auditOK i :=
  intervalSplit auditOK 90 96 103 checkedRange90_96 checkedRange96_103

private theorem checkedRange77_103 : ∀ i : Fin 206, 77 ≤ i.val → i.val < 103 → auditOK i :=
  intervalSplit auditOK 77 90 103 checkedRange77_90 checkedRange90_103

private theorem checkedRange51_103 : ∀ i : Fin 206, 51 ≤ i.val → i.val < 103 → auditOK i :=
  intervalSplit auditOK 51 77 103 checkedRange51_77 checkedRange77_103

private theorem checkedRange0_103 : ∀ i : Fin 206, 0 ≤ i.val → i.val < 103 → auditOK i :=
  intervalSplit auditOK 0 51 103 checkedRange0_51 checkedRange51_103

private theorem checkedRange103_104 : ∀ i : Fin 206, 103 ≤ i.val → i.val < 104 → auditOK i :=
  intervalSingle auditOK 103 (by decide) checkedR103

private theorem checkedRange104_105 : ∀ i : Fin 206, 104 ≤ i.val → i.val < 105 → auditOK i :=
  intervalSingle auditOK 104 (by decide) checkedR104

private theorem checkedRange105_106 : ∀ i : Fin 206, 105 ≤ i.val → i.val < 106 → auditOK i :=
  intervalSingle auditOK 105 (by decide) checkedR105

private theorem checkedRange104_106 : ∀ i : Fin 206, 104 ≤ i.val → i.val < 106 → auditOK i :=
  intervalSplit auditOK 104 105 106 checkedRange104_105 checkedRange105_106

private theorem checkedRange103_106 : ∀ i : Fin 206, 103 ≤ i.val → i.val < 106 → auditOK i :=
  intervalSplit auditOK 103 104 106 checkedRange103_104 checkedRange104_106

private theorem checkedRange106_107 : ∀ i : Fin 206, 106 ≤ i.val → i.val < 107 → auditOK i :=
  intervalSingle auditOK 106 (by decide) checkedR106

private theorem checkedRange107_108 : ∀ i : Fin 206, 107 ≤ i.val → i.val < 108 → auditOK i :=
  intervalSingle auditOK 107 (by decide) checkedR107

private theorem checkedRange108_109 : ∀ i : Fin 206, 108 ≤ i.val → i.val < 109 → auditOK i :=
  intervalSingle auditOK 108 (by decide) checkedR108

private theorem checkedRange107_109 : ∀ i : Fin 206, 107 ≤ i.val → i.val < 109 → auditOK i :=
  intervalSplit auditOK 107 108 109 checkedRange107_108 checkedRange108_109

private theorem checkedRange106_109 : ∀ i : Fin 206, 106 ≤ i.val → i.val < 109 → auditOK i :=
  intervalSplit auditOK 106 107 109 checkedRange106_107 checkedRange107_109

private theorem checkedRange103_109 : ∀ i : Fin 206, 103 ≤ i.val → i.val < 109 → auditOK i :=
  intervalSplit auditOK 103 106 109 checkedRange103_106 checkedRange106_109

private theorem checkedRange109_110 : ∀ i : Fin 206, 109 ≤ i.val → i.val < 110 → auditOK i :=
  intervalSingle auditOK 109 (by decide) checkedR109

private theorem checkedRange110_111 : ∀ i : Fin 206, 110 ≤ i.val → i.val < 111 → auditOK i :=
  intervalSingle auditOK 110 (by decide) checkedR110

private theorem checkedRange111_112 : ∀ i : Fin 206, 111 ≤ i.val → i.val < 112 → auditOK i :=
  intervalSingle auditOK 111 (by decide) checkedR111

private theorem checkedRange110_112 : ∀ i : Fin 206, 110 ≤ i.val → i.val < 112 → auditOK i :=
  intervalSplit auditOK 110 111 112 checkedRange110_111 checkedRange111_112

private theorem checkedRange109_112 : ∀ i : Fin 206, 109 ≤ i.val → i.val < 112 → auditOK i :=
  intervalSplit auditOK 109 110 112 checkedRange109_110 checkedRange110_112

private theorem checkedRange112_113 : ∀ i : Fin 206, 112 ≤ i.val → i.val < 113 → auditOK i :=
  intervalSingle auditOK 112 (by decide) checkedR112

private theorem checkedRange113_114 : ∀ i : Fin 206, 113 ≤ i.val → i.val < 114 → auditOK i :=
  intervalSingle auditOK 113 (by decide) checkedR113

private theorem checkedRange114_115 : ∀ i : Fin 206, 114 ≤ i.val → i.val < 115 → auditOK i :=
  intervalSingle auditOK 114 (by decide) checkedR114

private theorem checkedRange113_115 : ∀ i : Fin 206, 113 ≤ i.val → i.val < 115 → auditOK i :=
  intervalSplit auditOK 113 114 115 checkedRange113_114 checkedRange114_115

private theorem checkedRange112_115 : ∀ i : Fin 206, 112 ≤ i.val → i.val < 115 → auditOK i :=
  intervalSplit auditOK 112 113 115 checkedRange112_113 checkedRange113_115

private theorem checkedRange109_115 : ∀ i : Fin 206, 109 ≤ i.val → i.val < 115 → auditOK i :=
  intervalSplit auditOK 109 112 115 checkedRange109_112 checkedRange112_115

private theorem checkedRange103_115 : ∀ i : Fin 206, 103 ≤ i.val → i.val < 115 → auditOK i :=
  intervalSplit auditOK 103 109 115 checkedRange103_109 checkedRange109_115

private theorem checkedRange115_116 : ∀ i : Fin 206, 115 ≤ i.val → i.val < 116 → auditOK i :=
  intervalSingle auditOK 115 (by decide) checkedR115

private theorem checkedRange116_117 : ∀ i : Fin 206, 116 ≤ i.val → i.val < 117 → auditOK i :=
  intervalSingle auditOK 116 (by decide) checkedR116

private theorem checkedRange117_118 : ∀ i : Fin 206, 117 ≤ i.val → i.val < 118 → auditOK i :=
  intervalSingle auditOK 117 (by decide) checkedR117

private theorem checkedRange116_118 : ∀ i : Fin 206, 116 ≤ i.val → i.val < 118 → auditOK i :=
  intervalSplit auditOK 116 117 118 checkedRange116_117 checkedRange117_118

private theorem checkedRange115_118 : ∀ i : Fin 206, 115 ≤ i.val → i.val < 118 → auditOK i :=
  intervalSplit auditOK 115 116 118 checkedRange115_116 checkedRange116_118

private theorem checkedRange118_119 : ∀ i : Fin 206, 118 ≤ i.val → i.val < 119 → auditOK i :=
  intervalSingle auditOK 118 (by decide) checkedR118

private theorem checkedRange119_120 : ∀ i : Fin 206, 119 ≤ i.val → i.val < 120 → auditOK i :=
  intervalSingle auditOK 119 (by decide) checkedR119

private theorem checkedRange120_121 : ∀ i : Fin 206, 120 ≤ i.val → i.val < 121 → auditOK i :=
  intervalSingle auditOK 120 (by decide) checkedR120

private theorem checkedRange119_121 : ∀ i : Fin 206, 119 ≤ i.val → i.val < 121 → auditOK i :=
  intervalSplit auditOK 119 120 121 checkedRange119_120 checkedRange120_121

private theorem checkedRange118_121 : ∀ i : Fin 206, 118 ≤ i.val → i.val < 121 → auditOK i :=
  intervalSplit auditOK 118 119 121 checkedRange118_119 checkedRange119_121

private theorem checkedRange115_121 : ∀ i : Fin 206, 115 ≤ i.val → i.val < 121 → auditOK i :=
  intervalSplit auditOK 115 118 121 checkedRange115_118 checkedRange118_121

private theorem checkedRange121_122 : ∀ i : Fin 206, 121 ≤ i.val → i.val < 122 → auditOK i :=
  intervalSingle auditOK 121 (by decide) checkedR121

private theorem checkedRange122_123 : ∀ i : Fin 206, 122 ≤ i.val → i.val < 123 → auditOK i :=
  intervalSingle auditOK 122 (by decide) checkedR122

private theorem checkedRange123_124 : ∀ i : Fin 206, 123 ≤ i.val → i.val < 124 → auditOK i :=
  intervalSingle auditOK 123 (by decide) checkedR123

private theorem checkedRange122_124 : ∀ i : Fin 206, 122 ≤ i.val → i.val < 124 → auditOK i :=
  intervalSplit auditOK 122 123 124 checkedRange122_123 checkedRange123_124

private theorem checkedRange121_124 : ∀ i : Fin 206, 121 ≤ i.val → i.val < 124 → auditOK i :=
  intervalSplit auditOK 121 122 124 checkedRange121_122 checkedRange122_124

private theorem checkedRange124_125 : ∀ i : Fin 206, 124 ≤ i.val → i.val < 125 → auditOK i :=
  intervalSingle auditOK 124 (by decide) checkedR124

private theorem checkedRange125_126 : ∀ i : Fin 206, 125 ≤ i.val → i.val < 126 → auditOK i :=
  intervalSingle auditOK 125 (by decide) checkedR125

private theorem checkedRange124_126 : ∀ i : Fin 206, 124 ≤ i.val → i.val < 126 → auditOK i :=
  intervalSplit auditOK 124 125 126 checkedRange124_125 checkedRange125_126

private theorem checkedRange126_127 : ∀ i : Fin 206, 126 ≤ i.val → i.val < 127 → auditOK i :=
  intervalSingle auditOK 126 (by decide) checkedR126

private theorem checkedRange127_128 : ∀ i : Fin 206, 127 ≤ i.val → i.val < 128 → auditOK i :=
  intervalSingle auditOK 127 (by decide) checkedR127

private theorem checkedRange126_128 : ∀ i : Fin 206, 126 ≤ i.val → i.val < 128 → auditOK i :=
  intervalSplit auditOK 126 127 128 checkedRange126_127 checkedRange127_128

private theorem checkedRange124_128 : ∀ i : Fin 206, 124 ≤ i.val → i.val < 128 → auditOK i :=
  intervalSplit auditOK 124 126 128 checkedRange124_126 checkedRange126_128

private theorem checkedRange121_128 : ∀ i : Fin 206, 121 ≤ i.val → i.val < 128 → auditOK i :=
  intervalSplit auditOK 121 124 128 checkedRange121_124 checkedRange124_128

private theorem checkedRange115_128 : ∀ i : Fin 206, 115 ≤ i.val → i.val < 128 → auditOK i :=
  intervalSplit auditOK 115 121 128 checkedRange115_121 checkedRange121_128

private theorem checkedRange103_128 : ∀ i : Fin 206, 103 ≤ i.val → i.val < 128 → auditOK i :=
  intervalSplit auditOK 103 115 128 checkedRange103_115 checkedRange115_128

private theorem checkedRange128_129 : ∀ i : Fin 206, 128 ≤ i.val → i.val < 129 → auditOK i :=
  intervalSingle auditOK 128 (by decide) checkedR128

private theorem checkedRange129_130 : ∀ i : Fin 206, 129 ≤ i.val → i.val < 130 → auditOK i :=
  intervalSingle auditOK 129 (by decide) checkedR129

private theorem checkedRange130_131 : ∀ i : Fin 206, 130 ≤ i.val → i.val < 131 → auditOK i :=
  intervalSingle auditOK 130 (by decide) checkedR130

private theorem checkedRange129_131 : ∀ i : Fin 206, 129 ≤ i.val → i.val < 131 → auditOK i :=
  intervalSplit auditOK 129 130 131 checkedRange129_130 checkedRange130_131

private theorem checkedRange128_131 : ∀ i : Fin 206, 128 ≤ i.val → i.val < 131 → auditOK i :=
  intervalSplit auditOK 128 129 131 checkedRange128_129 checkedRange129_131

private theorem checkedRange131_132 : ∀ i : Fin 206, 131 ≤ i.val → i.val < 132 → auditOK i :=
  intervalSingle auditOK 131 (by decide) checkedR131

private theorem checkedRange132_133 : ∀ i : Fin 206, 132 ≤ i.val → i.val < 133 → auditOK i :=
  intervalSingle auditOK 132 (by decide) checkedR132

private theorem checkedRange133_134 : ∀ i : Fin 206, 133 ≤ i.val → i.val < 134 → auditOK i :=
  intervalSingle auditOK 133 (by decide) checkedR133

private theorem checkedRange132_134 : ∀ i : Fin 206, 132 ≤ i.val → i.val < 134 → auditOK i :=
  intervalSplit auditOK 132 133 134 checkedRange132_133 checkedRange133_134

private theorem checkedRange131_134 : ∀ i : Fin 206, 131 ≤ i.val → i.val < 134 → auditOK i :=
  intervalSplit auditOK 131 132 134 checkedRange131_132 checkedRange132_134

private theorem checkedRange128_134 : ∀ i : Fin 206, 128 ≤ i.val → i.val < 134 → auditOK i :=
  intervalSplit auditOK 128 131 134 checkedRange128_131 checkedRange131_134

private theorem checkedRange134_135 : ∀ i : Fin 206, 134 ≤ i.val → i.val < 135 → auditOK i :=
  intervalSingle auditOK 134 (by decide) checkedR134

private theorem checkedRange135_136 : ∀ i : Fin 206, 135 ≤ i.val → i.val < 136 → auditOK i :=
  intervalSingle auditOK 135 (by decide) checkedR135

private theorem checkedRange136_137 : ∀ i : Fin 206, 136 ≤ i.val → i.val < 137 → auditOK i :=
  intervalSingle auditOK 136 (by decide) checkedR136

private theorem checkedRange135_137 : ∀ i : Fin 206, 135 ≤ i.val → i.val < 137 → auditOK i :=
  intervalSplit auditOK 135 136 137 checkedRange135_136 checkedRange136_137

private theorem checkedRange134_137 : ∀ i : Fin 206, 134 ≤ i.val → i.val < 137 → auditOK i :=
  intervalSplit auditOK 134 135 137 checkedRange134_135 checkedRange135_137

private theorem checkedRange137_138 : ∀ i : Fin 206, 137 ≤ i.val → i.val < 138 → auditOK i :=
  intervalSingle auditOK 137 (by decide) checkedR137

private theorem checkedRange138_139 : ∀ i : Fin 206, 138 ≤ i.val → i.val < 139 → auditOK i :=
  intervalSingle auditOK 138 (by decide) checkedR138

private theorem checkedRange137_139 : ∀ i : Fin 206, 137 ≤ i.val → i.val < 139 → auditOK i :=
  intervalSplit auditOK 137 138 139 checkedRange137_138 checkedRange138_139

private theorem checkedRange139_140 : ∀ i : Fin 206, 139 ≤ i.val → i.val < 140 → auditOK i :=
  intervalSingle auditOK 139 (by decide) checkedR139

private theorem checkedRange140_141 : ∀ i : Fin 206, 140 ≤ i.val → i.val < 141 → auditOK i :=
  intervalSingle auditOK 140 (by decide) checkedR140

private theorem checkedRange139_141 : ∀ i : Fin 206, 139 ≤ i.val → i.val < 141 → auditOK i :=
  intervalSplit auditOK 139 140 141 checkedRange139_140 checkedRange140_141

private theorem checkedRange137_141 : ∀ i : Fin 206, 137 ≤ i.val → i.val < 141 → auditOK i :=
  intervalSplit auditOK 137 139 141 checkedRange137_139 checkedRange139_141

private theorem checkedRange134_141 : ∀ i : Fin 206, 134 ≤ i.val → i.val < 141 → auditOK i :=
  intervalSplit auditOK 134 137 141 checkedRange134_137 checkedRange137_141

private theorem checkedRange128_141 : ∀ i : Fin 206, 128 ≤ i.val → i.val < 141 → auditOK i :=
  intervalSplit auditOK 128 134 141 checkedRange128_134 checkedRange134_141

private theorem checkedRange141_142 : ∀ i : Fin 206, 141 ≤ i.val → i.val < 142 → auditOK i :=
  intervalSingle auditOK 141 (by decide) checkedR141

private theorem checkedRange142_143 : ∀ i : Fin 206, 142 ≤ i.val → i.val < 143 → auditOK i :=
  intervalSingle auditOK 142 (by decide) checkedR142

private theorem checkedRange143_144 : ∀ i : Fin 206, 143 ≤ i.val → i.val < 144 → auditOK i :=
  intervalSingle auditOK 143 (by decide) checkedR143

private theorem checkedRange142_144 : ∀ i : Fin 206, 142 ≤ i.val → i.val < 144 → auditOK i :=
  intervalSplit auditOK 142 143 144 checkedRange142_143 checkedRange143_144

private theorem checkedRange141_144 : ∀ i : Fin 206, 141 ≤ i.val → i.val < 144 → auditOK i :=
  intervalSplit auditOK 141 142 144 checkedRange141_142 checkedRange142_144

private theorem checkedRange144_145 : ∀ i : Fin 206, 144 ≤ i.val → i.val < 145 → auditOK i :=
  intervalSingle auditOK 144 (by decide) checkedR144

private theorem checkedRange145_146 : ∀ i : Fin 206, 145 ≤ i.val → i.val < 146 → auditOK i :=
  intervalSingle auditOK 145 (by decide) checkedR145

private theorem checkedRange146_147 : ∀ i : Fin 206, 146 ≤ i.val → i.val < 147 → auditOK i :=
  intervalSingle auditOK 146 (by decide) checkedR146

private theorem checkedRange145_147 : ∀ i : Fin 206, 145 ≤ i.val → i.val < 147 → auditOK i :=
  intervalSplit auditOK 145 146 147 checkedRange145_146 checkedRange146_147

private theorem checkedRange144_147 : ∀ i : Fin 206, 144 ≤ i.val → i.val < 147 → auditOK i :=
  intervalSplit auditOK 144 145 147 checkedRange144_145 checkedRange145_147

private theorem checkedRange141_147 : ∀ i : Fin 206, 141 ≤ i.val → i.val < 147 → auditOK i :=
  intervalSplit auditOK 141 144 147 checkedRange141_144 checkedRange144_147

private theorem checkedRange147_148 : ∀ i : Fin 206, 147 ≤ i.val → i.val < 148 → auditOK i :=
  intervalSingle auditOK 147 (by decide) checkedR147

private theorem checkedRange148_149 : ∀ i : Fin 206, 148 ≤ i.val → i.val < 149 → auditOK i :=
  intervalSingle auditOK 148 (by decide) checkedR148

private theorem checkedRange149_150 : ∀ i : Fin 206, 149 ≤ i.val → i.val < 150 → auditOK i :=
  intervalSingle auditOK 149 (by decide) checkedR149

private theorem checkedRange148_150 : ∀ i : Fin 206, 148 ≤ i.val → i.val < 150 → auditOK i :=
  intervalSplit auditOK 148 149 150 checkedRange148_149 checkedRange149_150

private theorem checkedRange147_150 : ∀ i : Fin 206, 147 ≤ i.val → i.val < 150 → auditOK i :=
  intervalSplit auditOK 147 148 150 checkedRange147_148 checkedRange148_150

private theorem checkedRange150_151 : ∀ i : Fin 206, 150 ≤ i.val → i.val < 151 → auditOK i :=
  intervalSingle auditOK 150 (by decide) checkedR150

private theorem checkedRange151_152 : ∀ i : Fin 206, 151 ≤ i.val → i.val < 152 → auditOK i :=
  intervalSingle auditOK 151 (by decide) checkedR151

private theorem checkedRange150_152 : ∀ i : Fin 206, 150 ≤ i.val → i.val < 152 → auditOK i :=
  intervalSplit auditOK 150 151 152 checkedRange150_151 checkedRange151_152

private theorem checkedRange152_153 : ∀ i : Fin 206, 152 ≤ i.val → i.val < 153 → auditOK i :=
  intervalSingle auditOK 152 (by decide) checkedR152

private theorem checkedRange153_154 : ∀ i : Fin 206, 153 ≤ i.val → i.val < 154 → auditOK i :=
  intervalSingle auditOK 153 (by decide) checkedR153

private theorem checkedRange152_154 : ∀ i : Fin 206, 152 ≤ i.val → i.val < 154 → auditOK i :=
  intervalSplit auditOK 152 153 154 checkedRange152_153 checkedRange153_154

private theorem checkedRange150_154 : ∀ i : Fin 206, 150 ≤ i.val → i.val < 154 → auditOK i :=
  intervalSplit auditOK 150 152 154 checkedRange150_152 checkedRange152_154

private theorem checkedRange147_154 : ∀ i : Fin 206, 147 ≤ i.val → i.val < 154 → auditOK i :=
  intervalSplit auditOK 147 150 154 checkedRange147_150 checkedRange150_154

private theorem checkedRange141_154 : ∀ i : Fin 206, 141 ≤ i.val → i.val < 154 → auditOK i :=
  intervalSplit auditOK 141 147 154 checkedRange141_147 checkedRange147_154

private theorem checkedRange128_154 : ∀ i : Fin 206, 128 ≤ i.val → i.val < 154 → auditOK i :=
  intervalSplit auditOK 128 141 154 checkedRange128_141 checkedRange141_154

private theorem checkedRange103_154 : ∀ i : Fin 206, 103 ≤ i.val → i.val < 154 → auditOK i :=
  intervalSplit auditOK 103 128 154 checkedRange103_128 checkedRange128_154

private theorem checkedRange154_155 : ∀ i : Fin 206, 154 ≤ i.val → i.val < 155 → auditOK i :=
  intervalSingle auditOK 154 (by decide) checkedR154

private theorem checkedRange155_156 : ∀ i : Fin 206, 155 ≤ i.val → i.val < 156 → auditOK i :=
  intervalSingle auditOK 155 (by decide) checkedR155

private theorem checkedRange156_157 : ∀ i : Fin 206, 156 ≤ i.val → i.val < 157 → auditOK i :=
  intervalSingle auditOK 156 (by decide) checkedR156

private theorem checkedRange155_157 : ∀ i : Fin 206, 155 ≤ i.val → i.val < 157 → auditOK i :=
  intervalSplit auditOK 155 156 157 checkedRange155_156 checkedRange156_157

private theorem checkedRange154_157 : ∀ i : Fin 206, 154 ≤ i.val → i.val < 157 → auditOK i :=
  intervalSplit auditOK 154 155 157 checkedRange154_155 checkedRange155_157

private theorem checkedRange157_158 : ∀ i : Fin 206, 157 ≤ i.val → i.val < 158 → auditOK i :=
  intervalSingle auditOK 157 (by decide) checkedR157

private theorem checkedRange158_159 : ∀ i : Fin 206, 158 ≤ i.val → i.val < 159 → auditOK i :=
  intervalSingle auditOK 158 (by decide) checkedR158

private theorem checkedRange159_160 : ∀ i : Fin 206, 159 ≤ i.val → i.val < 160 → auditOK i :=
  intervalSingle auditOK 159 (by decide) checkedR159

private theorem checkedRange158_160 : ∀ i : Fin 206, 158 ≤ i.val → i.val < 160 → auditOK i :=
  intervalSplit auditOK 158 159 160 checkedRange158_159 checkedRange159_160

private theorem checkedRange157_160 : ∀ i : Fin 206, 157 ≤ i.val → i.val < 160 → auditOK i :=
  intervalSplit auditOK 157 158 160 checkedRange157_158 checkedRange158_160

private theorem checkedRange154_160 : ∀ i : Fin 206, 154 ≤ i.val → i.val < 160 → auditOK i :=
  intervalSplit auditOK 154 157 160 checkedRange154_157 checkedRange157_160

private theorem checkedRange160_161 : ∀ i : Fin 206, 160 ≤ i.val → i.val < 161 → auditOK i :=
  intervalSingle auditOK 160 (by decide) checkedR160

private theorem checkedRange161_162 : ∀ i : Fin 206, 161 ≤ i.val → i.val < 162 → auditOK i :=
  intervalSingle auditOK 161 (by decide) checkedR161

private theorem checkedRange162_163 : ∀ i : Fin 206, 162 ≤ i.val → i.val < 163 → auditOK i :=
  intervalSingle auditOK 162 (by decide) checkedR162

private theorem checkedRange161_163 : ∀ i : Fin 206, 161 ≤ i.val → i.val < 163 → auditOK i :=
  intervalSplit auditOK 161 162 163 checkedRange161_162 checkedRange162_163

private theorem checkedRange160_163 : ∀ i : Fin 206, 160 ≤ i.val → i.val < 163 → auditOK i :=
  intervalSplit auditOK 160 161 163 checkedRange160_161 checkedRange161_163

private theorem checkedRange163_164 : ∀ i : Fin 206, 163 ≤ i.val → i.val < 164 → auditOK i :=
  intervalSingle auditOK 163 (by decide) checkedR163

private theorem checkedRange164_165 : ∀ i : Fin 206, 164 ≤ i.val → i.val < 165 → auditOK i :=
  intervalSingle auditOK 164 (by decide) checkedR164

private theorem checkedRange163_165 : ∀ i : Fin 206, 163 ≤ i.val → i.val < 165 → auditOK i :=
  intervalSplit auditOK 163 164 165 checkedRange163_164 checkedRange164_165

private theorem checkedRange165_166 : ∀ i : Fin 206, 165 ≤ i.val → i.val < 166 → auditOK i :=
  intervalSingle auditOK 165 (by decide) checkedR165

private theorem checkedRange166_167 : ∀ i : Fin 206, 166 ≤ i.val → i.val < 167 → auditOK i :=
  intervalSingle auditOK 166 (by decide) checkedR166

private theorem checkedRange165_167 : ∀ i : Fin 206, 165 ≤ i.val → i.val < 167 → auditOK i :=
  intervalSplit auditOK 165 166 167 checkedRange165_166 checkedRange166_167

private theorem checkedRange163_167 : ∀ i : Fin 206, 163 ≤ i.val → i.val < 167 → auditOK i :=
  intervalSplit auditOK 163 165 167 checkedRange163_165 checkedRange165_167

private theorem checkedRange160_167 : ∀ i : Fin 206, 160 ≤ i.val → i.val < 167 → auditOK i :=
  intervalSplit auditOK 160 163 167 checkedRange160_163 checkedRange163_167

private theorem checkedRange154_167 : ∀ i : Fin 206, 154 ≤ i.val → i.val < 167 → auditOK i :=
  intervalSplit auditOK 154 160 167 checkedRange154_160 checkedRange160_167

private theorem checkedRange167_168 : ∀ i : Fin 206, 167 ≤ i.val → i.val < 168 → auditOK i :=
  intervalSingle auditOK 167 (by decide) checkedR167

private theorem checkedRange168_169 : ∀ i : Fin 206, 168 ≤ i.val → i.val < 169 → auditOK i :=
  intervalSingle auditOK 168 (by decide) checkedR168

private theorem checkedRange169_170 : ∀ i : Fin 206, 169 ≤ i.val → i.val < 170 → auditOK i :=
  intervalSingle auditOK 169 (by decide) checkedR169

private theorem checkedRange168_170 : ∀ i : Fin 206, 168 ≤ i.val → i.val < 170 → auditOK i :=
  intervalSplit auditOK 168 169 170 checkedRange168_169 checkedRange169_170

private theorem checkedRange167_170 : ∀ i : Fin 206, 167 ≤ i.val → i.val < 170 → auditOK i :=
  intervalSplit auditOK 167 168 170 checkedRange167_168 checkedRange168_170

private theorem checkedRange170_171 : ∀ i : Fin 206, 170 ≤ i.val → i.val < 171 → auditOK i :=
  intervalSingle auditOK 170 (by decide) checkedR170

private theorem checkedRange171_172 : ∀ i : Fin 206, 171 ≤ i.val → i.val < 172 → auditOK i :=
  intervalSingle auditOK 171 (by decide) checkedR171

private theorem checkedRange172_173 : ∀ i : Fin 206, 172 ≤ i.val → i.val < 173 → auditOK i :=
  intervalSingle auditOK 172 (by decide) checkedR172

private theorem checkedRange171_173 : ∀ i : Fin 206, 171 ≤ i.val → i.val < 173 → auditOK i :=
  intervalSplit auditOK 171 172 173 checkedRange171_172 checkedRange172_173

private theorem checkedRange170_173 : ∀ i : Fin 206, 170 ≤ i.val → i.val < 173 → auditOK i :=
  intervalSplit auditOK 170 171 173 checkedRange170_171 checkedRange171_173

private theorem checkedRange167_173 : ∀ i : Fin 206, 167 ≤ i.val → i.val < 173 → auditOK i :=
  intervalSplit auditOK 167 170 173 checkedRange167_170 checkedRange170_173

private theorem checkedRange173_174 : ∀ i : Fin 206, 173 ≤ i.val → i.val < 174 → auditOK i :=
  intervalSingle auditOK 173 (by decide) checkedR173

private theorem checkedRange174_175 : ∀ i : Fin 206, 174 ≤ i.val → i.val < 175 → auditOK i :=
  intervalSingle auditOK 174 (by decide) checkedR174

private theorem checkedRange175_176 : ∀ i : Fin 206, 175 ≤ i.val → i.val < 176 → auditOK i :=
  intervalSingle auditOK 175 (by decide) checkedR175

private theorem checkedRange174_176 : ∀ i : Fin 206, 174 ≤ i.val → i.val < 176 → auditOK i :=
  intervalSplit auditOK 174 175 176 checkedRange174_175 checkedRange175_176

private theorem checkedRange173_176 : ∀ i : Fin 206, 173 ≤ i.val → i.val < 176 → auditOK i :=
  intervalSplit auditOK 173 174 176 checkedRange173_174 checkedRange174_176

private theorem checkedRange176_177 : ∀ i : Fin 206, 176 ≤ i.val → i.val < 177 → auditOK i :=
  intervalSingle auditOK 176 (by decide) checkedR176

private theorem checkedRange177_178 : ∀ i : Fin 206, 177 ≤ i.val → i.val < 178 → auditOK i :=
  intervalSingle auditOK 177 (by decide) checkedR177

private theorem checkedRange176_178 : ∀ i : Fin 206, 176 ≤ i.val → i.val < 178 → auditOK i :=
  intervalSplit auditOK 176 177 178 checkedRange176_177 checkedRange177_178

private theorem checkedRange178_179 : ∀ i : Fin 206, 178 ≤ i.val → i.val < 179 → auditOK i :=
  intervalSingle auditOK 178 (by decide) checkedR178

private theorem checkedRange179_180 : ∀ i : Fin 206, 179 ≤ i.val → i.val < 180 → auditOK i :=
  intervalSingle auditOK 179 (by decide) checkedR179

private theorem checkedRange178_180 : ∀ i : Fin 206, 178 ≤ i.val → i.val < 180 → auditOK i :=
  intervalSplit auditOK 178 179 180 checkedRange178_179 checkedRange179_180

private theorem checkedRange176_180 : ∀ i : Fin 206, 176 ≤ i.val → i.val < 180 → auditOK i :=
  intervalSplit auditOK 176 178 180 checkedRange176_178 checkedRange178_180

private theorem checkedRange173_180 : ∀ i : Fin 206, 173 ≤ i.val → i.val < 180 → auditOK i :=
  intervalSplit auditOK 173 176 180 checkedRange173_176 checkedRange176_180

private theorem checkedRange167_180 : ∀ i : Fin 206, 167 ≤ i.val → i.val < 180 → auditOK i :=
  intervalSplit auditOK 167 173 180 checkedRange167_173 checkedRange173_180

private theorem checkedRange154_180 : ∀ i : Fin 206, 154 ≤ i.val → i.val < 180 → auditOK i :=
  intervalSplit auditOK 154 167 180 checkedRange154_167 checkedRange167_180

private theorem checkedRange180_181 : ∀ i : Fin 206, 180 ≤ i.val → i.val < 181 → auditOK i :=
  intervalSingle auditOK 180 (by decide) checkedR180

private theorem checkedRange181_182 : ∀ i : Fin 206, 181 ≤ i.val → i.val < 182 → auditOK i :=
  intervalSingle auditOK 181 (by decide) checkedR181

private theorem checkedRange182_183 : ∀ i : Fin 206, 182 ≤ i.val → i.val < 183 → auditOK i :=
  intervalSingle auditOK 182 (by decide) checkedR182

private theorem checkedRange181_183 : ∀ i : Fin 206, 181 ≤ i.val → i.val < 183 → auditOK i :=
  intervalSplit auditOK 181 182 183 checkedRange181_182 checkedRange182_183

private theorem checkedRange180_183 : ∀ i : Fin 206, 180 ≤ i.val → i.val < 183 → auditOK i :=
  intervalSplit auditOK 180 181 183 checkedRange180_181 checkedRange181_183

private theorem checkedRange183_184 : ∀ i : Fin 206, 183 ≤ i.val → i.val < 184 → auditOK i :=
  intervalSingle auditOK 183 (by decide) checkedR183

private theorem checkedRange184_185 : ∀ i : Fin 206, 184 ≤ i.val → i.val < 185 → auditOK i :=
  intervalSingle auditOK 184 (by decide) checkedR184

private theorem checkedRange185_186 : ∀ i : Fin 206, 185 ≤ i.val → i.val < 186 → auditOK i :=
  intervalSingle auditOK 185 (by decide) checkedR185

private theorem checkedRange184_186 : ∀ i : Fin 206, 184 ≤ i.val → i.val < 186 → auditOK i :=
  intervalSplit auditOK 184 185 186 checkedRange184_185 checkedRange185_186

private theorem checkedRange183_186 : ∀ i : Fin 206, 183 ≤ i.val → i.val < 186 → auditOK i :=
  intervalSplit auditOK 183 184 186 checkedRange183_184 checkedRange184_186

private theorem checkedRange180_186 : ∀ i : Fin 206, 180 ≤ i.val → i.val < 186 → auditOK i :=
  intervalSplit auditOK 180 183 186 checkedRange180_183 checkedRange183_186

private theorem checkedRange186_187 : ∀ i : Fin 206, 186 ≤ i.val → i.val < 187 → auditOK i :=
  intervalSingle auditOK 186 (by decide) checkedR186

private theorem checkedRange187_188 : ∀ i : Fin 206, 187 ≤ i.val → i.val < 188 → auditOK i :=
  intervalSingle auditOK 187 (by decide) checkedR187

private theorem checkedRange188_189 : ∀ i : Fin 206, 188 ≤ i.val → i.val < 189 → auditOK i :=
  intervalSingle auditOK 188 (by decide) checkedR188

private theorem checkedRange187_189 : ∀ i : Fin 206, 187 ≤ i.val → i.val < 189 → auditOK i :=
  intervalSplit auditOK 187 188 189 checkedRange187_188 checkedRange188_189

private theorem checkedRange186_189 : ∀ i : Fin 206, 186 ≤ i.val → i.val < 189 → auditOK i :=
  intervalSplit auditOK 186 187 189 checkedRange186_187 checkedRange187_189

private theorem checkedRange189_190 : ∀ i : Fin 206, 189 ≤ i.val → i.val < 190 → auditOK i :=
  intervalSingle auditOK 189 (by decide) checkedR189

private theorem checkedRange190_191 : ∀ i : Fin 206, 190 ≤ i.val → i.val < 191 → auditOK i :=
  intervalSingle auditOK 190 (by decide) checkedR190

private theorem checkedRange189_191 : ∀ i : Fin 206, 189 ≤ i.val → i.val < 191 → auditOK i :=
  intervalSplit auditOK 189 190 191 checkedRange189_190 checkedRange190_191

private theorem checkedRange191_192 : ∀ i : Fin 206, 191 ≤ i.val → i.val < 192 → auditOK i :=
  intervalSingle auditOK 191 (by decide) checkedR191

private theorem checkedRange192_193 : ∀ i : Fin 206, 192 ≤ i.val → i.val < 193 → auditOK i :=
  intervalSingle auditOK 192 (by decide) checkedR192

private theorem checkedRange191_193 : ∀ i : Fin 206, 191 ≤ i.val → i.val < 193 → auditOK i :=
  intervalSplit auditOK 191 192 193 checkedRange191_192 checkedRange192_193

private theorem checkedRange189_193 : ∀ i : Fin 206, 189 ≤ i.val → i.val < 193 → auditOK i :=
  intervalSplit auditOK 189 191 193 checkedRange189_191 checkedRange191_193

private theorem checkedRange186_193 : ∀ i : Fin 206, 186 ≤ i.val → i.val < 193 → auditOK i :=
  intervalSplit auditOK 186 189 193 checkedRange186_189 checkedRange189_193

private theorem checkedRange180_193 : ∀ i : Fin 206, 180 ≤ i.val → i.val < 193 → auditOK i :=
  intervalSplit auditOK 180 186 193 checkedRange180_186 checkedRange186_193

private theorem checkedRange193_194 : ∀ i : Fin 206, 193 ≤ i.val → i.val < 194 → auditOK i :=
  intervalSingle auditOK 193 (by decide) checkedR193

private theorem checkedRange194_195 : ∀ i : Fin 206, 194 ≤ i.val → i.val < 195 → auditOK i :=
  intervalSingle auditOK 194 (by decide) checkedR194

private theorem checkedRange195_196 : ∀ i : Fin 206, 195 ≤ i.val → i.val < 196 → auditOK i :=
  intervalSingle auditOK 195 (by decide) checkedR195

private theorem checkedRange194_196 : ∀ i : Fin 206, 194 ≤ i.val → i.val < 196 → auditOK i :=
  intervalSplit auditOK 194 195 196 checkedRange194_195 checkedRange195_196

private theorem checkedRange193_196 : ∀ i : Fin 206, 193 ≤ i.val → i.val < 196 → auditOK i :=
  intervalSplit auditOK 193 194 196 checkedRange193_194 checkedRange194_196

private theorem checkedRange196_197 : ∀ i : Fin 206, 196 ≤ i.val → i.val < 197 → auditOK i :=
  intervalSingle auditOK 196 (by decide) checkedR196

private theorem checkedRange197_198 : ∀ i : Fin 206, 197 ≤ i.val → i.val < 198 → auditOK i :=
  intervalSingle auditOK 197 (by decide) checkedR197

private theorem checkedRange198_199 : ∀ i : Fin 206, 198 ≤ i.val → i.val < 199 → auditOK i :=
  intervalSingle auditOK 198 (by decide) checkedR198

private theorem checkedRange197_199 : ∀ i : Fin 206, 197 ≤ i.val → i.val < 199 → auditOK i :=
  intervalSplit auditOK 197 198 199 checkedRange197_198 checkedRange198_199

private theorem checkedRange196_199 : ∀ i : Fin 206, 196 ≤ i.val → i.val < 199 → auditOK i :=
  intervalSplit auditOK 196 197 199 checkedRange196_197 checkedRange197_199

private theorem checkedRange193_199 : ∀ i : Fin 206, 193 ≤ i.val → i.val < 199 → auditOK i :=
  intervalSplit auditOK 193 196 199 checkedRange193_196 checkedRange196_199

private theorem checkedRange199_200 : ∀ i : Fin 206, 199 ≤ i.val → i.val < 200 → auditOK i :=
  intervalSingle auditOK 199 (by decide) checkedR199

private theorem checkedRange200_201 : ∀ i : Fin 206, 200 ≤ i.val → i.val < 201 → auditOK i :=
  intervalSingle auditOK 200 (by decide) checkedR200

private theorem checkedRange201_202 : ∀ i : Fin 206, 201 ≤ i.val → i.val < 202 → auditOK i :=
  intervalSingle auditOK 201 (by decide) checkedR201

private theorem checkedRange200_202 : ∀ i : Fin 206, 200 ≤ i.val → i.val < 202 → auditOK i :=
  intervalSplit auditOK 200 201 202 checkedRange200_201 checkedRange201_202

private theorem checkedRange199_202 : ∀ i : Fin 206, 199 ≤ i.val → i.val < 202 → auditOK i :=
  intervalSplit auditOK 199 200 202 checkedRange199_200 checkedRange200_202

private theorem checkedRange202_203 : ∀ i : Fin 206, 202 ≤ i.val → i.val < 203 → auditOK i :=
  intervalSingle auditOK 202 (by decide) checkedR202

private theorem checkedRange203_204 : ∀ i : Fin 206, 203 ≤ i.val → i.val < 204 → auditOK i :=
  intervalSingle auditOK 203 (by decide) checkedR203

private theorem checkedRange202_204 : ∀ i : Fin 206, 202 ≤ i.val → i.val < 204 → auditOK i :=
  intervalSplit auditOK 202 203 204 checkedRange202_203 checkedRange203_204

private theorem checkedRange204_205 : ∀ i : Fin 206, 204 ≤ i.val → i.val < 205 → auditOK i :=
  intervalSingle auditOK 204 (by decide) checkedR204

private theorem checkedRange205_206 : ∀ i : Fin 206, 205 ≤ i.val → i.val < 206 → auditOK i :=
  intervalSingle auditOK 205 (by decide) checkedR205

private theorem checkedRange204_206 : ∀ i : Fin 206, 204 ≤ i.val → i.val < 206 → auditOK i :=
  intervalSplit auditOK 204 205 206 checkedRange204_205 checkedRange205_206

private theorem checkedRange202_206 : ∀ i : Fin 206, 202 ≤ i.val → i.val < 206 → auditOK i :=
  intervalSplit auditOK 202 204 206 checkedRange202_204 checkedRange204_206

private theorem checkedRange199_206 : ∀ i : Fin 206, 199 ≤ i.val → i.val < 206 → auditOK i :=
  intervalSplit auditOK 199 202 206 checkedRange199_202 checkedRange202_206

private theorem checkedRange193_206 : ∀ i : Fin 206, 193 ≤ i.val → i.val < 206 → auditOK i :=
  intervalSplit auditOK 193 199 206 checkedRange193_199 checkedRange199_206

private theorem checkedRange180_206 : ∀ i : Fin 206, 180 ≤ i.val → i.val < 206 → auditOK i :=
  intervalSplit auditOK 180 193 206 checkedRange180_193 checkedRange193_206

private theorem checkedRange154_206 : ∀ i : Fin 206, 154 ≤ i.val → i.val < 206 → auditOK i :=
  intervalSplit auditOK 154 180 206 checkedRange154_180 checkedRange180_206

private theorem checkedRange103_206 : ∀ i : Fin 206, 103 ≤ i.val → i.val < 206 → auditOK i :=
  intervalSplit auditOK 103 154 206 checkedRange103_154 checkedRange154_206

private theorem checkedRange0_206 : ∀ i : Fin 206, 0 ≤ i.val → i.val < 206 → auditOK i :=
  intervalSplit auditOK 0 103 206 checkedRange0_103 checkedRange103_206

theorem checkedAudits : BB6.Agent3D0LF1Spine.CheckedAudits audits := by
  intro i
  exact checkedRange0_206 i (Nat.zero_le _) i.isLt

theorem parent_cover :
    BB6Coverage.Cover
      (BB6.Agent13BlankDelay.WeightedBound BB6.Agent3Raw139D0OneLFTarget.largeBound)
      BB6.Agent3D0LF1Spine.pRoot :=
  BB6.Agent3D0LF1Spine.parent_cover_conditional audits checkedAudits safe3506

theorem parent_champion_cover :
    BB6Coverage.Cover
      (BB6.Agent13BlankDelay.WeightedBound (BB6ChampionArithmetic.proposedTM63Moves + 7))
      BB6.Agent3D0LF1Spine.pRoot := by
  exact BB6.Agent3Raw139D0OneLFTarget.lift_hybrid_cover
    BB6.Agent3D0LF1Spine.pRoot parent_cover

#print axioms parent_champion_cover
end BB6.Agent3D0LF1Aggregate
