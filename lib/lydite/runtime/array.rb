# frozen_string_literal: true

module Lydite
  module Runtime
    # Not updating in place: without reference counts an array may be shared.
    def lean_mk_empty_array_with_capacity(_capacity) = EMPTY_ARRAY
    def lean_array_mk(list) = list_to_a(list).freeze
    def lean_array_to_list(arr) = list_of(arr)
    def lean_array_get_size(arr) = arr.size
    def lean_array_fget_borrowed(arr, i) = arr[i]
    def lean_array_push(arr, x) = (arr + [x]).freeze

    EMPTY_ARRAY = [].freeze
  end
end
